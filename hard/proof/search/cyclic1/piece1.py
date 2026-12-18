"""Triple angles with the two incident piece lengths. Factor the face bounds by path potentials."""
from high import *
from altgen1 import cyc,rel
from words1 import choices
def getname(title):
 if title.startswith('L'):
  _,n,j=title.split('_')
  return 6,rel(cyc(next(w for i,w,s in choices(int(n)) if i==int(j))))
 return {'s':(6,'bABAAbABBAA'),'o':(6,'bbbaBBaa'),'1':Cs[1],'2':Cs[2],'5':Cs[51],'12':Cs[12],'21':Cs[21]}[title]
class Piece:
 def __init__(self,p,r):
  w=Weight(p,r) if isinstance(r,str) else r
  self.w=w;self.p=p;self.r=r
  P=defaultdict(list)
  for i in w.C:
   for l in w.pre[i]:
    j,k=i,l
    for n in range(1,w.m+1):
     if n>1 and (i==j or l==k):break
     if k not in w.pre[j]:break
     P[i,n].append(l)
     j=w.pr[j];k=w.nx[k]
     if (w.v[j]+w.v[k])%p:break
  self.P=P
  def shapes():
   for cell in getattr(w,"base",[tuple(range(w.m))]):
    m=len(cell)
    for n in range(m,0,-1):
     for f in it.combinations(cell,n):
      h=tuple((v-u-1)%m+1 for u,v in zip(f[-1:]+f[:-1],f))
      if all(P[i,k] for i,k in zip(f,h)):yield f,h
  self.F=list(it.islice(shapes(),5000))
  if len(self.F)>=5000:raise OverflowError
  self.nodes=[(l,i,k) for (i,k),L in P.items() for l in L]
  ix={n:j for j,n in enumerate(self.nodes)}
  self.N=len(ix);self.minlen=3
  self.names=[None];self.ix={}
  def var(key):
   if key not in self.ix:self.ix[key]=len(self.names);self.names.append(key)
   return self.ix[key]
  self.rows=[];self.verts=[];self.tbl={};self.faces=[]
  for ff,hh in self.F:
   mats=[]
   for k,i in enumerate(ff):
    v=ff[(k+1)%len(ff)]
    a=hh[k];b=hh[(k+1)%len(ff)]
    M=[]
    for l in P[i,a]:
     row=[]
     for s in P[v,b]:
      j=s
      for _ in range(b):j=w.nx[j]
      tag=(l,a,i,b,j);k0=var(min(tag,(~j,b,~i,a,~l)))
      if tag not in self.tbl:
       self.tbl[tag]=k0
       self.verts.extend([(ix[l,i,a],ix[i,j,b],w.v[i]%p,k0),(ix[~j,~i,b],ix[~i,~l,a],-w.v[i]%p,k0)])
      row.append(k0)
     M.append(row)
    mats.append(np.array(M))
   self.faces.append(mats)
  self.m=len(self.names)
  if self.m>30000:raise OverflowError
  self.verts=np.array(self.verts,dtype=np.int32)
  # For each face and choice of its first incoming neighbor, use longest path through layers.
  for j,mats in enumerate(self.faces):
   k=min(range(len(mats)),key=lambda i:len(mats[i]))
   mats=mats[k:]+mats[:k]
   for start in range(len(mats[0])):
    for pos,M in enumerate(mats):
     for (a,b),v in np.ndenumerate(M):
      if not pos and a!=start or pos==len(mats)-1 and b!=start:continue
      z=[(v,1)]
      if pos:z.append((var(('f',j,start,pos,a)),1))
      if pos<len(mats)-1:z.append((var(('f',j,start,pos+1,b)),-1))
      self.rows.append((len(mats)-2 if pos==len(mats)-1 else 0,z))
  self.n=len(self.names)
 def solve(self,title,steps=150,show=False):
  from scipy.optimize._highspy._core import _Highs
  h=_Highs()
  for k,v in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex'),('simplex_strategy',1)]:h.setOptionValue(k,v)
  n=self.n
  h.addCols(n,np.array([-1.]+[0.]*(n-1)),np.zeros(n),np.r_[np.ones(self.m)*2,np.full(n-self.m,20.)],0,np.zeros(n,dtype=np.int32),np.zeros(0,dtype=np.int32),np.zeros(0))
  def add(R):
   if not R:return
   ii,jj,vv=zip(*[(j,i,z) for j,(_,terms) in enumerate(R) for i,z in terms])
   A=sp.coo_matrix((np.array(vv,dtype=float),(ii,jj)),shape=(len(R),n)).tocsr()
   h.addRows(len(R),np.full(len(R),-1.e30),np.array([a for a,_ in R],float),A.nnz,A.indptr,A.indices,A.data)
  print(title,self.r,'shapes',len(self.F),'angles',self.m,'nodes',self.N,'vars',n,'rows',len(self.rows),flush=True)
  t=time.time();add(self.rows);self.seen=set()
  for it0 in range(steps):
   h.run();assert h.modelStatusToString(h.getModelStatus())=='Optimal'
   x=self.wt=np.array(h.getSolution().col_value);cap=x[0]
   new=[]
   for r in violations(self.N,self.p,self.minlen,self.verts,x,cap,5):
    z=tuple(sorted(r))
    if z not in self.seen:
     self.seen.add(z);new.append((0,[(0,1)]+[(i,-1)for i in z]))
   if not it0%5 or not new or cap<2-1.e-7:
    print(title,it0,round(time.time()-t,2),'cost',round(cap,10),'cycles',len(self.seen),'add',len(new),flush=True)
   if not new or cap<2-1.e-7 and not show:
    self.dual=np.array(h.getSolution().row_dual)
    pickle.dump(self,open('piece'+title+'.pkl','wb'));return cap
   add(new);self.rows.extend(new)
if __name__=='__main__':
 for title in sys.argv[1:]:
  q=Piece(*getname(title));q.solve(title,show=True)
