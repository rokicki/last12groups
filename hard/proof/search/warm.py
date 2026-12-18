from columns import *
from scipy.optimize._highspy._core import _Highs,HighsStatus
from scipy.sparse import lil_matrix
class Fast(Col):
 def __init__(self,b,i,old,hd):
  super().__init__(b,i,seed=False)
  d=pickle.load(open(old+'.pkl','rb'))
  for r in d['R']:self.addrow(*r)
  self.B=d['B'];self.columns=d['columns'];self.cn=set(self.columns)
  self.c0=self.B.shape[1]-len(self.columns)
  self.rr=csr_matrix((0,self.n)); self.edges=[]
  self.extra=hd; self.h=h=_Highs()
  for k,v in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex'),('simplex_strategy',1),('dual_feasibility_tolerance',1.e-8),('primal_feasibility_tolerance',1.e-8)]:h.setOptionValue(k,v)
  self.ncols=0
  self.nrows=0
  self.extraA=None
  self.priority=1
 def setup(self):
  h=self.h
  n=self.B.shape[1]
  if self.ncols<n:
   coef=np.zeros(n-self.ncols)
   if self.ncols==0:coef[0]=-1.
   bound=np.full(len(coef),1.e30)
   if self.ncols==0:bound[0]=2.
   A=(self.rr@self.B[:,self.ncols:]).tocsc()
   A.data[abs(A.data)<1.e-8]=0;A.eliminate_zeros()
   assert h.addCols(len(coef),coef,np.zeros(len(coef)),bound,A.nnz,A.indptr,A.indices,A.data)==HighsStatus.kOk
   self.ncols=n
  rr=[];rhs=[]
  for typ,row in self.R[self.nrows:]:
   if typ=='V':
    rr.append([(0,1.)]+[(i,-1.) for i in row]);rhs.append(0.)
   elif typ=='N':rr.append([(row[0],-1.)]);rhs.append(-self.minimum)
   elif typ=='F':
    rr.append([(i,1.) for i in row]);rhs.append(len(row)-2)
   else:raise ValueError()
  if rr:
   M=matrix(rr,self.n)
   self.rr=vstack([self.rr,M],format='csr')
   A=(M@self.B).tocsr()
   A.data[abs(A.data)<1.e-8]=0;A.eliminate_zeros()
   assert h.addRows(len(rhs),np.full(len(rhs),-1.e30),np.array(rhs),A.nnz,A.indptr,A.indices,A.data)==HighsStatus.kOk
   self.nrows=len(self.R)
 def optimize(self):
  self.setup();h=self.h;h.run()
  if h.modelStatusToString(h.getModelStatus())!='Optimal':
   print(h.modelStatusToString(h.getModelStatus()),flush=True)
   raise RuntimeError
  x=h.getSolution()
  self.x=np.array(x.col_value);self.y=np.array(x.row_dual)
  self.dual=self.rr.T@self.y
  self.wt=self.B@self.x
  return self.wt[0]
 def price2(self,d,many=3):
  rng=np.random.default_rng(117)
  ans=[]
  for e,ids,A,H in self.groups:
   y=d[ids];peak=abs(y).max()
   if peak<1.e-9:continue
   y=y/peak
   if abs(y.sum())<1.e-9 and max(y)<1.e-8:continue
   touched=set()
   n=len(y)
   for count in range(many):
    c=np.r_[-y,y]+(rng.random(2*n)+.1)*self.penalty/n
    if count:c+=np.r_[u,-u]*rng.uniform(.01,.1)
    sol=linprog(c,H,np.zeros(H.shape[0]),bounds=(0,1),method='highs',options={'primal_feasibility_tolerance':1.e-8,'dual_feasibility_tolerance':1.e-9})
    w=sol.x[:n]-sol.x[n:]
    k=round((w@y)*peak,11)
    if k<5.e-8:
     if not count:break
     continue
    u=w*abs(y)
    assert (A@w).max()<1.e-7
    nz=np.where(abs(w)>1.e-7)[0]
    new=tuple((int(ids[a]),round(float(w[a]),12)) for a in nz)
    if new in self.cn:continue
    self.cn.add(new)
    ans.append((k,new,e))
  ans.sort(reverse=True)
  if ans:
   self.columns.extend([v for q,v,e in ans])
   self.B=hstack([self.B,matrix([v for q,v,e in ans],self.n).T],format='csr')
   print('  price',len(ans),'best',ans[0][0],ans[0][2], 'cols',len(self.columns),flush=True)
  return len(ans)
 def run(self,fn,limit=400):
  for step in range(limit):
   st=time.time();cap=self.optimize()
   stamp=time.time()
   x=self.wt
   c=Counter()
   for j in np.where(x[1:self.nv+1]<self.minimum-1.e-7)[0]:
    if self.addrow('N',(int(j+1),)):c['N']+=1
   for M,ok in zip(self.q.F,self.Fok):
    bad=x[M].sum(axis=1)-(M.shape[1]-2)
    idx=np.where(ok&(bad>2.e-7))[0]
    ok[idx]=False
    for row in M[idx].tolist():
     if self.addrow('F',tuple(row)):c['F']+=1
   if not c['N']:
    for y in violations(self.q.N,self.b.p,self.b.minlen,self.q.verts,x,cap-2.e-7,3):
     if self.addrow('V',y):c['V']+=1
   print(step,round(stamp-self.start,2),'lp',round(stamp-st,3),'sep',round(time.time()-stamp,3),
    'cap',round(cap,11),'rows',len(self.R),dict(c),'support',np.sum(np.abs(self.y)>1.e-7),'iter',self.h.getInfo().simplex_iteration_count,flush=True)
   if step%4==0 or not c:
    with open(fn+'.pkl','wb') as f:
     pickle.dump({k:getattr(self,k) for k in ['R','wt','x','y','columns','B','index','minimum']},f)
   if cap<2-1.e-7 and (not c or step%2==0):
    if self.price2(self.dual,self.extra):continue
   if not c:
    print('stopped',cap,flush=True)
    return
if __name__=='__main__':
 i=21
 s=Fast(Arc(*Cs[i]),i,sys.argv[1],int(sys.argv[2]))
 s.run('warm'+str(i))
