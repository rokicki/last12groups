from local import *
from high import _Highs
class Lp(LP):
 def __init__(self,b,quad=False):
  assert not quad
  self.b=b;self.quad=False;self.start=time.time();self.n=b.d+1
  self.verts=np.array([(a,c,v,k+1) for a,c,v,k in b.edges],dtype=np.int32)
  self.N=len(b.nodes)
  self.seen=set();self.data=[];self.high=h=_Highs()
  for k,v in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex'),('simplex_strategy',1)]:h.setOptionValue(k,v)
  n=self.n
  res=h.addCols(n,np.array([-1.]+[0.]*(n-1)),np.zeros(n),np.ones(n)*2,0,np.zeros(n,dtype=np.int32),np.zeros(0,dtype=np.int32),np.zeros(0))
  assert res==HighsStatus.kOk
  self.dp=[]
  for f in b.F:
   for i in f:
    for h in range(1,len(f)):
     U=b.allow[i,h]
     if not U:continue
     opts={}
     for depth in range(h,len(f)):
      for r in range(1,depth+1):
       if depth==h:
        if r!=h:continue
       elif depth-r<h:continue
       j=f[(i-f[0]+depth-r)%len(f)]
       V=b.allow[j,r]
       if not V:continue
       L=[]
       for s in range(1,len(f)-depth+1):
        t=f[(i-f[0]+depth)%len(f)]
        W=b.allow[t,s]
        if not W:continue
        C=np.asarray([[b.T[a,b.O[c]]+1 for c in W] for a in V],dtype=int)
        L.append(((depth+s,s),C))
       opts[depth,r]=L
     close={}
     for k in range(1,len(f)-h+1):
      j=f[(i-f[0]-k)%len(f)]
      V=b.allow[j,k]
      if not V:continue
      close[len(f),k]=np.asarray([[b.T[a,b.O[c]]+1 for c in U] for a in V],dtype=int)
     self.dp.append(((h,h),len(U),opts,close))
 def facestep(self,x):
  costs=x-1.
  for start,n,opts,close in self.dp:
   dp={start:np.where(np.eye(n),0.,-1e6)}
   ways={}
   for k,L in opts.items():
    if k not in dp:continue
    for j,C in L:
     W=dp[k][:,:,None]+costs[C]
     m=W.max(1)
     if j not in dp:
      dp[j]=m;ways[j]=[(k,C)]
     else:
      np.maximum(dp[j],m,out=dp[j]);ways[j].append((k,C))
   def restore(first,a,k):
    if k==start:
     assert first==a
     return ()
    for q,M in ways[k]:
     z=dp[q][first,:]+costs[M[:,a]];t=z.argmax()
     if z[t]+1.e-8>=dp[k][first,a]:
      return restore(first,t,q)+(int(M[t,a]),)
    raise ValueError('DP')
   for k,C in close.items():
    if k not in dp:continue
    wd=dp[k]+costs[C.T];maxw=wd.max(1)
    for a in np.where(maxw>-2.+1.e-7)[0]:
     j=wd[a].argmax()
     yield restore(a,j,k)+(int(C[j,a]),)
 def step(self,show=True):
  h=self.high;t=time.time();h.run()
  assert h.modelStatusToString(h.getModelStatus())=='Optimal'
  dt=time.time()-t
  x=self.wt=np.array(h.getSolution().col_value);cap=x[0]
  rows=[]
  def add(kind,it):
   for y in it:
    key=kind,tuple(sorted(y))
    if key not in self.seen:self.seen.add(key);rows.append((kind,y))
  add('F',self.facestep(x))
  add('V',violations(self.N,self.b.p,self.b.minlen,self.verts,x,cap,2))
  print('%5.1f lp %.3f di %.3f'%(time.time()-self.start,dt,time.time()-t-dt),'cost',round(cap,9),'rows',len(self.data),'add',Counter(k for k,w in rows),'iter',h.getInfo().simplex_iteration_count,flush=True)
  self.add(rows)
  if not rows:return 'done'
  if cap<2-1.e-7 and not show:return 'failed'
if __name__=='__main__':
 D=list(pickle.load(open('gauge.pkl','rb')))
 for arg in sys.argv[1:]:
  j,k=map(int,arg.split(','))
  p=Local(de(D,j,k));print(j,k,p.desc())
  q=Lp(p);q.solve('lp'+arg,True)
