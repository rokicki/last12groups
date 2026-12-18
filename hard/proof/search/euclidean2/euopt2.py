from euangle2 import *
from high import _Highs,HighsStatus,sp,np,I,D,V,ct,Off,Out,maxR,maxL
import time,pickle
PV=ct.CDLL('./pathviol.so').pathviol
PV.argtypes=[I,I,V,I,I,V,V,D,I,I,V,V,I,I];PV.restype=I
def violations(N,H,E,w,cap=2.,cover=1,col=1):
 assert E.dtype==H.dtype==np.int32 and E.flags.c_contiguous and H.flags.c_contiguous and w.dtype==np.double and w.flags.c_contiguous
 k=PV(N,len(H),H.ctypes.data,3,len(E),E.ctypes.data,w.ctypes.data,cap-2e-7,cover,col,Out.ctypes.data,Off.ctypes.data,maxL,maxR)
 if k<0:raise ValueError()
 for j in range(k):yield tuple(Out[Off[j]:Off[j+1]].tolist())
@lru_cache(None)
def groups(m):
 v=[H(a,b,r)for a,b,r in product(range(m),range(m),range(6))]
 ix={h:i for i,h in enumerate(v)}
 def id2(h):return ix[H(h[0]%m,h[1]%m,h[2])]
 M=np.array([[id2(t*h)for t in v]for h in v],np.int32)
 C=np.array([[(a+b)%6 for a in range(6)]for b in range(6)],np.int32)
 return M,C
def jumpid(h,e,m):
 if isinstance(h,int):return (h*2+3*e)%6
 x,y,j=h*bit(e)
 return (x%m*m+y%m)*6+j
class BaseLP:
 def setup(self,s):
  self.vars=[None];self.vtab={};self.abc=[];self.start=time.time();self.s=s
 def var(self,x):
  if x not in self.vtab:
   self.vtab[x]=len(self.vars);self.vars.append(x)
  return self.vtab[x]
 def initLP(self,lower=None,upper=None,cap=2.):
  h=self.hi=_Highs();n=len(self.vars)
  for k,v in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex'),('simplex_strategy',1)]:h.setOptionValue(k,v)
  lb=np.zeros(n)if lower is None else np.array(lower,float)
  ub=np.full(n,2.)if upper is None else np.array(upper,float)
  ub[0]=cap
  assert h.addCols(n,np.r_[-1.,np.zeros(n-1)],lb,ub,0,np.zeros(n,dtype=np.int32),np.zeros(0,dtype=np.int32),np.zeros(0))==HighsStatus.kOk
  self.rows=[];self.seen=set();self.add(self.abc)
 def add(self,terms):
  if not terms:return
  ll=[];row=[];col=[];data=[]
  for rhs,z in terms:
   i=len(ll);ll.append(rhs)
   for j,t in z:row.append(i);col.append(j);data.append(t)
  m=len(ll)
  X=sp.coo_matrix((np.array(data,dtype=float),(row,col)),shape=(m,len(self.vars))).tocsr()
  assert self.hi.addRows(m,np.full(m,-1e30),np.array(ll,dtype=float),X.nnz,X.indptr,X.indices,X.data)==HighsStatus.kOk
  self.rows.extend(terms)
 def cuts(self,x,cap):
  for n,M,E in self.graphs:
   yield from violations(n,M,E,x,cap,7,1)
 def solve(self,label,limit=100,show=False,log=5):
  h=self.hi
  for j in range(limit):
   h.run()
   assert h.modelStatusToString(h.getModelStatus())=='Optimal'
   x=self.wt=np.array(h.getSolution().col_value)
   cap=x[0];y=[]
   for t in self.cuts(x,cap):
    key=tuple(sorted(t))
    if key in self.seen:continue
    self.seen.add(key)
    y.append((0,[(0,1)]+[(k,-1)for k in t]))
   more=self.extra(x,cap) if hasattr(self,'extra')else []
   if j%log==0 or not y and not more or cap<2-1.e-7:
    print(label,j,round(time.time()-self.start,2),'n',len(self.vars),'rows',len(self.rows),'cap',round(cap,10),'cuts',len(y),len(more),'iters',h.getInfo().simplex_iteration_count,flush=True)
   if not y and not more or (cap<2-1.e-7 and not show):
    self.dual=np.array(h.getSolution().row_dual)
    pickle.dump({k:v for k,v in vars(self).items()if k!='hi'},open(label+'.pkl','wb'))
    return cap
   self.add(y+more)
class Side(BaseLP):
 def __init__(self,s,m):
  self.setup(s);self.m=m
  h=s.h;slot=s.slot
  ix=({},{})
  mat=[set(),set()];M=groups(m)
  point=self.point={};bud=self.bud={}
  def budget(i,k):
   if i<0:
    for j in range(k):i=s.pr[i]
    i=~i
   return self.var(('b',slot[i],k))
  for t in s.end:
   l,i,k,e=t
   a=slot[l];b=slot[i]
   point[t]=idx=self.var(('p',min((a,b),(~b,~a)),k,e))
   bud[i,k]=budget(i,k)
   tp=int(isinstance(h[l],int));nm=ix[tp]
   for v in [a,b]:
    if v not in nm:nm[v]=len(nm)
   mat[tp].add((nm[a],nm[b],jumpid(h[l],e,m),idx))
  self.graphs=[(len(o),v,np.array(sorted(Y),np.int32)) for o,v,Y in zip(ix,M,mat)]
  edges=set()
  for t,u1 in s.end.items():
   k=t[2]
   a,b=sorted((point[t],point[u1]));c,f=sorted((bud[t[1],k],bud[u1[1],k]))
   edges.add((a,b,c,f))
  self.abc=[(0,[(a,1),(b,1),(c,-1),(f,-1)])for a,b,c,f in sorted(edges)]
  for F in s.faces:
   for g,L in F:self.abc.append((len(g)-2,[(bud[j,k],1)for j,k in zip(g,L)]))
  nv=len(self.vars)
  self.initLP([0.]+[-8. if t[0]=='b'else 0. for t in self.vars[1:]],[8.]*nv)
if __name__=='__main__':
 m=int(sys.argv[1]);poss=possibilities()
 for i in map(int,sys.argv[2:]):
  s=Diag([(1,u)*3]+([] if i<0 else [poss[i]]))
  h=Side(s,m);h.solve('euo'+str(i)+'m'+str(m))
