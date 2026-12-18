"""Optimize compensation between faces and vertices one edge orbit at a time."""
import sys,time,pickle
from high import *
from fractions import Fraction
from collections import defaultdict
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,coo_matrix,hstack,vstack,eye
def matrix(c,num):
 r,i,x=zip(*((r,i,x) for r,row in enumerate(c) for i,x in row))
 return coo_matrix((x,(r,i)),shape=(len(c),num)).tocsr()

class Col:
 def __init__(self,b,index,seed=True,kind=0):
  self.b=b;self.index=index
  q=self.q=LP(b,True);self.start=time.time()
  self.n=q.n
  self.nv=len(set(q.hmap.values()))
  # Each face slot uses the two corners of the edge belonging to that face.
  # Each vertex slot uses the two adjacent corners at that vertex.
  J=[[] for _ in range(q.n)]
  J[0]=[(0,1.)]
  for (a,l,i,d),k in q.hmap.items():J[k]=[(1+b.T[a,l,i],.5),(1+b.T[l,i,d],.5)]
  for (c,l,i,d),k in q.fl.items():J[k]=[(1+b.T[c,b.pr[i],b.nx[l]],.5),(1+b.T[l,i,d],.5)]
  self.B=matrix(J,b.d+1)
  # partition quadruple constraints by edge orbit
  self.groups=[]
  def canon(l,i):
   j,r=b.pr[i],b.nx[l]
   return min((l,i),(j,r),(~i,~l),(~r,~j))
  G=defaultdict(set)
  for (a,l,i,d),k in q.hmap.items():G[canon(l,i)].add(k)
  for (c,l,i,d),k in q.fl.items():G[canon(l,i)].add(k)
  pc={k:e for e,cols in G.items() for k in cols}
  coll=defaultdict(list)
  for a,b1,c,d in q.pairs:
   e=pc[a]; assert pc[b1]==pc[c]==pc[d]==e
   coll[e].append([(a,1.),(b1,1.),(c,-1.),(d,-1.)])
  for e,v in G.items():
   ids=np.array(sorted(v));C=matrix(coll[e],self.n)
   assert not (C@self.B).nnz
   card=C[:,ids]
   self.groups.append((e,ids,card,hstack([card,-card]).tocsr()))
  self.tag={};self.R=[]; self.Fok=[np.ones(len(M),bool) for M in q.F]
  self.seen=set();self.cuts=[];self.cn=set()
  self.minimum=0;self.penalty=1.e-5
  self.h=_Highs() if False else None
  self.columns=[]
  self.extra=0;self.j=0
  if seed:self.importseed('B'+str(index)+'.pkl',kind)

 def importseed(self,fn,kind):
  d=pickle.load(open(fn,'rb'))
  F={}
  b=self.b
  for f,M in zip(b.F,self.q.F):
   for nbr,row in zip(it.product(*[b.pre[i] for i in f]),M):
    key=tuple(b.T[nbr[j-1],f[j-1],b.nx[nbr[j]]]+1 for j in range(len(f)))
    F[key]=tuple(map(int,row))
  T=defaultdict(list)
  for w,k in b.T.items():T[k+1].append(w)
  def find(k):
   def dfs(t):
    if len(t)==len(k):
     if t[-1][1:]==t[0][:-1]:
      return tuple(self.q.hmap[t[ii-1]+(t[ii][2],)] for ii in range(len(t)))
     return
    for a in T[k[len(t)]]:
     if not t or a[:-1]==t[-1][1:]:
      r=dfs(t+[a])
      if r:return r
   r=dfs([])
   assert r,k
   return r
  for (tp,row),dv in zip(d['data'],d['dual']):
   if kind==1 and abs(dv)<1.e-8:continue
   self.addrow(tp,F[row] if tp=='F' else find(row))

 def addrow(self,typ,x):
  k=typ,tuple(sorted(x))
  if k in self.seen:return False
  self.seen.add(k);self.R.append((typ,x))
  return True

 def price(self,d,noise=None):
  ans=[]
  for e,ids,A,H in self.groups:
   y=d[ids];peak=abs(y).max()
   if peak<1.e-9:continue
   y=y/peak
   c=np.r_[-y,y]+self.penalty/len(y)
   sol=linprog(c,H,np.zeros(H.shape[0]),bounds=(0,1),method='highs',options={'primal_feasibility_tolerance':1.e-8,'dual_feasibility_tolerance':1.e-9})
   assert sol.success
   w=sol.x[:len(y)]-sol.x[len(y):]
   k=round((w@y)*peak,11)
   if k>5.e-8:
    assert (A@w).max()<1.e-7
    nz=np.where(abs(w)>1.e-7)[0]
    new=tuple((int(ids[a]),round(float(w[a]),10)) for a in nz)
    if new in self.cn:continue
    self.cn.add(new)
    ans.append((k,new,e))
  ans.sort(reverse=True)
  if ans:
   self.columns.extend([v for q,v,e in ans])
   self.B=hstack([self.B,matrix([v for q,v,e in ans],self.n).T],format='csr')
   print('  price',len(ans),'best',ans[0][0],ans[0][2], 'cols',len(self.columns),flush=True)
  return len(ans)

 def optimize(self,show=False):
  rr=[]; rhs=[]
  for typ,row in self.R:
   if typ=='V':
    rr.append([(0,1.)]+[(i,-1.) for i in row]);rhs.append(0.)
   elif typ=='N':
    rr.append([(row[0],-1.)]);rhs.append(-self.minimum)
   else:
    rr.append([(i,1.) for i in row]);rhs.append(len(row)-2)
  L=matrix(rr,self.n)
  A=L@self.B
  n=A.shape[1]
  c=np.zeros(n);c[0]=-1
  opts={'primal_feasibility_tolerance':1.e-8,'dual_feasibility_tolerance':1.e-8}
  parts=[(0.,2.)]+[(0.,None)]*(n-1)
  sol=linprog(c,A,np.array(rhs),bounds=parts,method='highs-ds',options=opts)
  if not sol.success:print(sol.message); raise RuntimeError
  self.sol=sol;self.dual=L.T@sol.ineqlin.marginals
  x=self.wt=self.B@sol.x
  return x[0]
 def run(self,fn,limit=200,quota=1000,freq=4):
  for step in range(limit):
   tt=time.time();cap=self.optimize()
   t=time.time()
   x=self.wt
   c=Counter()
   for j in np.where(x[1:self.nv+1]<self.minimum-1.e-7)[0]:
    if self.addrow('N',(int(j+1),)):c['N']+=1
   for M,ok in zip(self.q.F,self.Fok):
    bad=x[M].sum(axis=1)-(M.shape[1]-2)
    idx=np.where(ok&(bad>2.e-7))[0]
    if len(idx)>quota:idx=idx[np.argpartition(bad[idx],-quota)[-quota:]]
    ok[idx]=False
    for row in M[idx].tolist():
     if self.addrow('F',tuple(row)):c['F']+=1
   if not c['N'] or step%3==0:
    for y in violations(self.q.N,self.b.p,self.b.minlen,self.q.verts,x,cap-2.e-7,1):
     if self.addrow('V',y):c['V']+=1
   print(step,round(t-self.start,2),'lp',round(t-tt,3),'sep',round(time.time()-t,3),
    'cap',round(cap,10),'rows',len(self.R),dict(c),'support',np.sum(np.abs(self.sol.ineqlin.marginals)>1.e-7),flush=True)
   if step%3==0 or not c:
    with open(fn+'.pkl','wb') as f:
     pickle.dump({k:getattr(self,k) for k in ['R','wt','sol','columns','B','index','minimum']},f)
   if cap<2-1.e-7 and (step%freq==0 or not c):
    if self.price(self.dual):continue
   if not c:
    print('stopped',cap,flush=True)
    return
if __name__=='__main__':
 i=int(sys.argv[1])
 s=Col(Arc(*Cs[i]),i,kind=int(sys.argv[2]) if len(sys.argv)>2 else 0)
 s.run('col'+str(i))
