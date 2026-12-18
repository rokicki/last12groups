from warm import *
from scipy.sparse import coo_matrix
import inspect
class Mixed(Fast):
 def __init__(self,old,groups,include=1,alg='highs-ds'):
  super().__init__(Arc(*Cs[21]),21,old,1)
  self.gset=set(groups)
  self.alg=alg
  self.base=self.B[:,:self.c0].tocsr()
  self.block=[g for g in self.groups if g[0] in self.gset]
  self.groups=[g for g in self.groups if g[0] not in self.gset]
  self.coords=sorted(set(i for e,ids,A,H in self.block for i in ids))
  forbid=set(self.coords)
  self.columns=[c for c in self.columns if c[0][0] not in forbid] if include else []
  self.cn=set(self.columns)
  self.idmap={i:self.c0+k for k,i in enumerate(self.coords)}
  self.base=lil_matrix(self.base)
  for i in self.coords:self.base[i,:]=0
  self.base=self.base.tocsr()
  srow=[]; ztab={}
  for (l,i),_,_,_ in self.block:
   j,r=self.b.pr[i],self.b.nx[l]
   for a,c in it.product(self.b.pre[l],self.b.pre[j]):
    zz=self.c0+len(self.coords)+len(ztab)
    ztab[a,c,l,i]=zz
    for d in self.b.post[i]:
     srow.append([(self.idmap[self.q.hmap[a,l,i,d]],1.),(self.idmap[self.q.fl[c,l,i,d]],-1.),(zz,-1.)])
    for d in self.b.post[r]:
     srow.append([(self.idmap[self.q.hmap[c,j,r,d]],1.),(self.idmap[self.q.fl[a,j,r,d]],-1.),(zz,1.)])
  self.ztab=ztab
  self.nfixed=self.c0+len(self.coords)+len(ztab)
  self.edge=matrix(srow,self.nfixed)
  locmat=coo_matrix((np.ones(len(self.coords)),(self.coords,range(len(self.coords)))),shape=(self.n,self.nfixed-self.c0))
  self.B=hstack([self.base,locmat],format='csr')
  if self.columns:self.B=hstack([self.B,matrix(self.columns,self.n).T],format='csr')
  self.lower=np.array([0.]*self.c0+[0. if k<=self.nv else -1.e30 for k in self.coords]+[-1.e30]*len(ztab))
  self.freeze=0
  self.limit=1.e-7
  self.neg=0
  self.rows=csr_matrix((0,self.n));self.rh=[]
  print('start',self.nfixed,self.edge.shape,self.B.shape,len(self.R),flush=True)
 def solve(self,caponly=False):
  rr=[]
  for typ,row in self.R[len(self.rh):]:
   if typ=='V':
    rr.append([(0,1.)]+[(i,-1.) for i in row]);self.rh.append(0.)
   elif typ=='N':rr.append([(row[0],-1.)]);self.rh.append(-self.minimum)
   elif typ=='F':
    rr.append([(i,1.) for i in row]);self.rh.append(len(row)-2)
   else:raise ValueError()
  if rr:self.rows=vstack([self.rows,matrix(rr,self.n)],format='csr')
  nh=self.B.shape[1]
  A=vstack([self.rows@self.B,hstack([self.edge,csr_matrix((self.edge.shape[0],nh-self.nfixed))])],format='csr')
  rhs=np.r_[self.rh,np.zeros(self.edge.shape[0])]
  A.data[abs(A.data)<1.e-8]=0;A.eliminate_zeros()
  c=np.zeros(nh);c[0]=-1
  low=np.r_[self.lower,np.zeros(nh-self.nfixed)]
  if caponly:low[0]=2.
  upper=np.full(nh,1.e30);upper[0]=2.
  bds=np.stack((low,upper),axis=1)
  opts={'primal_feasibility_tolerance':1.e-8,'dual_feasibility_tolerance':1.e-8}
  sol=linprog(c,A,rhs,bounds=bds,method=self.alg,options=opts)
  if not sol.success:raise RuntimeError(sol.message)
  self.x=sol.x;self.y=sol.ineqlin.marginals[:len(self.rh)]
  self.dual=self.rows.T@self.y
  self.wt=self.B@self.x
  self.iters=sol.nit
  return self.wt[0]
 def run(self,fn,limit=120):
  for step in range(limit):
   st=time.time();cap=self.solve();stamp=time.time()
   x=self.wt;c=Counter()
   for j in np.where(x[1:self.nv+1]<self.minimum-1.e-7)[0]:
    if self.addrow('N',(int(j+1),)):c['N']+=1
   for M,ok in zip(self.q.F,self.Fok):
    bad=x[M].sum(axis=1)-(M.shape[1]-2)
    idx=np.where(ok&(bad>2.e-7))[0]
    ok[idx]=False
    for row in M[idx].tolist():
     if self.addrow('F',tuple(row)):c['F']+=1
   if not c['N']:
    for y in violations(self.q.N,self.b.p,self.b.minlen,self.q.verts,x,cap-2.e-7,4):
     if self.addrow('V',y):c['V']+=1
   print(step,round(stamp-self.start,2),'lp',round(stamp-st,3),'sep',round(time.time()-stamp,3),
    'cap',round(cap,11),'rows',len(self.R),dict(c),'support',np.sum(np.abs(self.y)>1.e-7),'iter',self.iters,flush=True)
   with open(fn+'.pkl','wb') as f:
    pickle.dump({k:getattr(self,k) for k in ['R','wt','x','y','columns','B','index','minimum','ztab','edge','lower']},f)
   if cap<2-1.e-7 and (not c or step%3==0):
    if self.price2(self.dual,1):continue
   if not c:
    print('stopped',cap,flush=True)
    return
if __name__=='__main__':
 groups=[(-12,8),(-7,-4),(-7,-3),(-5,-1),(-3,-1),(-4,-1),(-10,-2),(-3,-5),(-10,6)]
 old=sys.argv[1];n=int(sys.argv[2])
 s=Mixed(old,groups[:n],alg=sys.argv[3] if len(sys.argv)>3 else 'highs-ds')
 s.run('mix'+str(n))
