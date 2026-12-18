from high import *
from high import _Highs
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check21 import arc,nxt,prev,turn,faces,left as ls,right as rs,letter,read_table
from itertools import product
from collections import defaultdict
def prepare(h=0,flip=False):
 t=13;left={i:l[:] for i,l in ls.items()};Arc=list(arc)+[t]
 sb=-1 if flip else 1
 left[t]=[i for i in arc if len(arc[nxt[i]])==1 and letter(arc[nxt[i]][0])[0]==-sb]
 for i in arc:
  if len(arc[i])==1 and letter(arc[i][0])[0]==-sb:left[i].append(t)
 nxt[t]=prev[t]=t
 turn[t]=(h-sb)%4
 right={i:[j for j in Arc if i in left[j]] for i in Arc}
 return Arc,left,right,t
class Boundary:
 def __init__(self,h=0,cost=1.,flip=False,table=None):
  Arc,L,R,t=prepare(h,flip)
  self.start=time.time()
  self.h=h;self.t=t
  D,V,F=read_table(Path(__file__).with_name("nonnegative21.txt")) if table is None else table
  self.fixed=fixed={**{('V',k):v/D for k,v in V.items()},**{('F',k):v/D for k,v in F.items()}}
  self.tab=T={('obj',()):0}
  self.lb=[-10.];self.ub=[4.]
  self.extra=[]
  def new(kind,k):
   o=(kind,k)
   if o not in T:
    T[o]=len(T)
    lo,hi=(0.,2.) if kind=='V' else (-4.,4.)
    if o in fixed:lo=hi=fixed[o]
    else:self.extra.append(o)
    self.lb.append(lo);self.ub.append(hi)
   return T[o]
  self.rr=[];self.rh=[]
  def row(terms,bound=0):self.rr.append(terms);self.rh.append(bound)
  pairs=[(l,i) for i in Arc for l in L[i]]
  self.pairs=pairs
  self.vert=vv={}
  for l,i in pairs:
   for a in L[l]:
    for b in R[i]:vv[a,l,i,b]=new('V',(a,l,i,b))
  self.face=ff={}
  for l,i in pairs:
   for c in L[prev[i]]:
    for b in R[i]:ff[c,l,i,b]=new('F',(c,l,i,b))
  # edge separation in blocks, including only blocks with exterior involvement.
  for l,i in pairs:
   j,r=prev[i],nxt[l]
   if (l,i)>(j,r):continue
   for a,c in product(L[l],L[j]):
    if t not in (l,i,a,c) and t not in R[i] and t not in R[r]:continue
    z=new('Z',(l,i,a,c))
    for b in R[i]:row([(vv[a,l,i,b],1.),(ff[c,l,i,b],-1.),(z,-1.)])
    for d in R[r]:row([(vv[c,j,r,d],1.),(ff[a,j,r,d],-1.),(z,1.)])
  for f in faces:
   for ng in product(*(L[i] for i in f)):
    if t not in ng:continue
    row([(ff[ng[k-1],ng[k],i,nxt[ng[(k+1)%len(f)]]],1.) for k,i in enumerate(f)],len(f)-2)
  # Potential for the exterior so all cyclic allocations <= length * goal.
  for c,l,a in product(L[t],repeat=3):
   row([(ff[c,l,t,nxt[a]],1.),(0,-1.),(new('P',(l,a)),-1.),(new('P',(c,l)),1.)])
  # Order the new triples first. The old cycles have already been checked.
  nodes=sorted({(a,l,i) for a,l,i,b in vv},key=lambda e:t not in e)
  self.N=len(nodes);idx={u:k for k,u in enumerate(nodes)}
  self.verts=np.asarray([(idx[a,l,i],idx[l,i,b],turn[i],k) for (a,l,i,b),k in vv.items()],np.int32)
  self.hi=hi=_Highs()
  for k,v in [('output_flag',False),('threads',1),('presolve','on'),('solver','simplex'),('simplex_strategy',1)]:hi.setOptionValue(k,v)
  n=len(T)
  res=hi.addCols(n,np.array([1.]+[0.]*(n-1)),np.asarray(self.lb),np.asarray(self.ub),0,np.zeros(n,dtype=np.int32),np.zeros(0,dtype=np.int32),np.zeros(0))
  assert res==HighsStatus.kOk
  self.done=0;self.cycs=set()
  print('init',h,n,len(self.rr),len(self.extra),self.N,round(time.time()-self.start,2),flush=True)
 def step(self):
  a=len(self.rr)-self.done
  rs=[];cs=[];vals=[]
  for j,r in enumerate(self.rr[self.done:]):
   for i,w in r:rs.append(j);cs.append(i);vals.append(w)
  A=sp.coo_matrix((vals,(rs,cs)),shape=(a,len(self.tab))).tocsr();hi=self.hi
  assert hi.addRows(a,np.full(a,-1e30),np.asarray(self.rh[self.done:],dtype=float),A.nnz,A.indptr,A.indices,A.data)==HighsStatus.kOk
  self.done+=a
  hi.run()
  if hi.modelStatusToString(hi.getModelStatus())!='Optimal':print(hi.modelStatusToString(hi.getModelStatus()));return True
  x=np.asarray(hi.getSolution().col_value);self.x=x
  if x[0]>1+1e-7:print('infeasible',x[0],flush=True);return True
  for y in violations(self.N,4,3,self.verts,x,2.,5):
   k=tuple(sorted(y))
   if k in self.cycs:continue
   self.cycs.add(k);self.rr.append([(j,-1.) for j in y]);self.rh.append(-2.)
  print(round(time.time()-self.start,2),'rows',self.done,'bound',x[0],'add',len(self.rr)-self.done,'it',hi.getInfo().simplex_iteration_count,flush=True)
  if len(self.rr)==self.done:
   pickle.dump({k:v for k,v in vars(self).items() if k!='hi'},open('out'+str(self.h)+'.pkl','wb'));return True
if __name__=='__main__':
 from high import _Highs
 for h in sys.argv[1:]:
  b=Boundary(int(h))
  for n in range(120):
   if b.step():break
