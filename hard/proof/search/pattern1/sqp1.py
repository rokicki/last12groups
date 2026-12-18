"""Triple angle weights, plus signed transfers via potentials on directed nodes."""
from high import *
from high import _Highs

class Gauge(LP):
 def __init__(self,seed,subset,wide):
  q=pickle.load(open(seed,'rb'))
  for name in ('b','n','verts','N','F','quad','pairs','hmap','fl','tab'):
   if name in q:setattr(self,name,q[name])
  b=self.b
  # A new node potential may change the two sides of a corner oppositely.
  # Its sign reverses under the mirror operation.
  def pot(l,i):
   if subset and min(len(b.f[l]),len(b.f[i]))>2:return 0
   j=~i,~l
   if j==(l,i):return 0
   if j<(l,i):return -pot(*j)
   if j not in self.vars:self.vars[j]=self.n;self.n+=1
   return self.vars[j]
  self.orig=self.n
  self.vars={}
  self.plus=np.zeros(self.orig,np.int32); self.minus=self.plus.copy()
  for j,(l,i,r) in enumerate(b.t,1):
   self.plus[j]=pot(i,r);self.minus[j]=pot(l,i)
  print('sizes',self.orig,self.n,flush=True)
  self.nx=self.n
  self.high=h=_Highs()
  for j,v in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex'),('simplex_strategy',1)]:h.setOptionValue(j,v)
  hi=np.full(self.n,wide,dtype=float);hi[0]=2.
  lo=np.zeros(self.n);lo[self.orig:]=-wide
  assert h.addCols(self.n,np.array([-1.]+[0.]*(self.n-1)),lo,hi,0,np.zeros(self.n,dtype=np.int32),np.zeros(0,dtype=np.int32),np.zeros(0))==HighsStatus.kOk
  self.data=[];self.seen=set()
  self.start=time.time()
  self.add(q['data'])
 def add(self,data):
  rows=[];cols=[];vals=[];rhs=[]
  old=len(self.data)
  for t,y in data:
   key=(t,tuple(sorted(y)))
   if key in self.seen:continue
   self.seen.add(key);self.data.append((t,y))
   r=len(rhs);rhs.append(len(y)-2. if t=='F' else 0.)
   if t=='V':rows.append(r);cols.append(0);vals.append(1.)
   for j in y:
    rows.append(r);cols.append(j);vals.append(1. if t=='F' else -1.)
    if t=='F':
     for k in self.plus[j],-self.minus[j]:
      if k:
       rows.append(r);cols.append(abs(k));vals.append(1. if k>0 else -1.)
  m=len(rhs)
  if not m:return 0
  A=sp.coo_matrix((np.array(vals,dtype=float),(rows,cols)),shape=(m,self.n)).tocsr()
  A.eliminate_zeros()
  assert self.high.addRows(m,np.full(m,-1.e30),np.array(rhs,dtype=float),A.nnz,A.indptr,A.indices,A.data)==HighsStatus.kOk
  return m
 def solve(self,name,limit=120,extra=0):
  h=self.high
  for step in range(limit):
   t=time.time()
   h.run()
   assert 'Optimal'==h.modelStatusToString(h.getModelStatus()),h.getModelStatus()
   x=np.array(h.getSolution().col_value)
   q=x[:self.orig].copy()
   for u,v in ((self.plus,1),(self.minus,-1)):
    q+=v*np.sign(u)*x[np.abs(u)]
   self.wt=x;self.angles=q
   print(step,'time',round(time.time()-self.start,2),'simplex',h.getInfo().simplex_iteration_count,'N',len(self.data),'bound',x[0],'min',min(q),flush=True)
   if x[0]<1.9999999 and step>=extra:break
   rows=[]
   for M in self.F:
    bad=q[M].sum(axis=1)-(M.shape[1]-2)
    idx=np.where(bad>1.e-7)[0]
    if len(idx)>1500:idx=idx[np.argpartition(bad[idx],-1500)[-1500:]]
    rows.extend(('F',tuple(y))for y in M[idx].tolist())
   for y in violations(self.N,self.b.p,self.b.minlen,self.verts,x,x[0],2):rows.append(('V',y))
   print('cuts',Counter(k for k,_ in rows),flush=True)
   if not self.add(rows):
    assert not rows
    break
  dual=np.array(h.getSolution().row_dual)
  sol={k:v for k,v in vars(self).items()if k not in ('high','seen')}
  sol['dual']=dual
  with open(name+'.pkl','wb')as f:pickle.dump(sol,f)
if __name__=='__main__':
 s,name,subset,wide=sys.argv[1:5]
 inst=Gauge(s+'.pkl',int(subset),float(wide))
 inst.solve(name)
