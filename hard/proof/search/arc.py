from refwt import *
import heapq
class Arc:
 def __init__(self,p,r,uncompress=False):
  w=Weight(p,r);m=self.m=w.m
  self.w=w; self.p=p
  def arc(i,j):
   h=w.nx[i]; a=[h]
   while h!=j: h=w.nx[h]; a.append(h)
   return a
  # possible arcs gluing to any other
  def comp(a,b):
   if len(a)!=len(b):return False
   for i,j in zip(a,reversed(b)):
    if w.b[i]!=-w.b[j] or j==~w.pr[i]:return False
   for i,j in zip(a[:-1],reversed(b[:-1])):
    if (w.v[i]+w.v[j])%p:return False
   return True
  def options(a):
   return [j for j in w.C if comp(a,arcend(j,len(a)))]
  def arcend(j,h):
   if h==1:return [j]
   return arcend(w.pr[j],h-1)+[j]
  self.C=[]; self.F=[];self.arc={};self.pos={};self.nx={};self.pr={};self.f={}
  n=0
  for k in range(m,0,-1):
   if k!=m and uncompress:continue
   for s in it.combinations(range(m),k):
    aa=[arc(x,y) for x,y in zip(s[-1:]+s[:-1],s)]
    if not all(options(a) for a in aa): continue
    ff=tuple(range(n,n+k));n+=k;self.F.append(ff)
    for i,u in enumerate(ff):
     self.pos[u]=s[i];self.pos[~u]=~s[i]
     self.f[u]=self.f[~u]=ff
     self.C.extend((u,~u))
     self.nx[u]=v=ff[(i+1)%k];self.nx[~v]=~u
     self.pr[v]=u;self.pr[~u]=~v
     self.arc[u]=aa[i];self.arc[~u]=[~w.pr[i] for i in reversed(aa[(i+1)%k])]
  self.n=n; self.v={i:w.v[self.pos[i]] for i in self.C}
  self.pre={i:[j for j in self.C if comp(self.arc[i],self.arc[self.nx[j]])] for i in self.C}
  self.post={i:[j for j in self.C if i in self.pre[j]] for i in self.C}
  self.T=T={};self.t=[]
  for i in range(n):
   for l,r in it.product(self.pre[i],self.post[i]):
    T[l,i,r]=T[~r,~i,~l]=len(self.t);self.t.append((l,i,r))
  self.d=len(self.t)
  self.nodes=nodes=[(l,i) for i in self.C for l in self.pre[i]]
  self.ix=ix={a:i for i,a in enumerate(nodes)}
  self.edges=[(ix[l,i],ix[i,r],self.v[i]%p,k) for (l,i,r),k in T.items()]
  self.minlen=2 if uncompress else 3
  self.cycs=[]; self.fcs=[];self.hist=set()
 def facecosts(self,wt,limit=200):
  for f in self.F:
   # all neighbor choices, vectorized
   sizes=tuple(len(self.pre[i]) for i in f)
   M=np.zeros(sizes)
   for j,i in enumerate(f):
    N=np.array([[wt[self.T[l,i,self.nx[r]]] for r in self.pre[self.nx[i]]] for l in self.pre[i]])
    if j+1==len(f):M+=N.T.reshape((sizes[0],)+(1,)*(len(f)-2)+(sizes[-1],))
    else:M+=N.reshape((1,)*j+N.shape+(1,)*(len(f)-2-j))
   mask=np.where(M.ravel()>len(f)-2+1e-7)[0]
   if len(mask)>limit:mask=mask[np.argpartition(M.ravel()[mask],-limit)[-limit:]]
   for tup in zip(*np.unravel_index(mask,sizes)):
    nbr=[self.pre[i][j] for i,j in zip(f,tup)]
    yield [self.T[nbr[j-1],f[j-1],self.nx[nbr[j]]] for j in range(len(f))]
 def cycles(self,wt,cap=2-1e-7):
  p=self.p; V=len(self.nodes)
  adj=defaultdict(list)
  for a,b,v,k in self.edges:
   for i in range(p):adj[a*p+i].append((b*p+(i+v)%p,max(0,wt[k]),k))
  for start in range(0,V*p,p):
   heap=[(0,start,())]; seen=set()
   while heap:
    d,u,path=heapq.heappop(heap)
    # before depth 2 segregate
    state=(u,min(self.minlen-1,len(path)))
    if state in seen:continue
    seen.add(state)
    for v,w,k in adj[u]:
     val=d+w
     if val>=cap:continue
     if v==start and len(path)+1>=self.minlen:yield path+(k,)
     if (v,self.minlen-1) not in seen:heapq.heappush(heap,(val,v,path+(k,)))
 def solve(self,dbg=0,show=False,steps=100):
  n=self.d
  for step in range(steps):
   rows=[]; cols=[]; data=[]
   self.seq=self.fcs+self.cycs
   for i,g in enumerate(self.seq):
    for a in g:rows.append(i);cols.append(a);data.append(1 if i<len(self.fcs) else -1)
    if i>=len(self.fcs):rows.append(i);cols.append(n);data.append(1)
   A=sp.coo_matrix((data,(rows,cols)),shape=(len(self.seq),n+1)).tocsr()
   res=linprog([0]*n+[-1],A,[len(f)-2 for f in self.fcs]+[0]*len(self.cycs),bounds=[(0,2)]*n+[(0,2)])
   if not res.success: raise RuntimeError(res.message)
   cur=res.x[-1]
   if dbg:print(step,cur,len(self.fcs),len(self.cycs),flush=True)
   if cur<2-1e-7 and not show:return 'fail',cur,len(self.fcs),len(self.cycs)
   wt=res.x[:-1]; old=len(self.hist)
   for kind,iterator in [(self.cycs,self.cycles(wt,cur-1e-7)),(self.fcs,self.facecosts(wt))]:
    for c in iterator:
     key=(int(kind is self.cycs),tuple(sorted(c)))
     if key in self.hist:continue
     self.hist.add(key);kind.append(c)
   if len(self.hist)==old:break
  else:return 'limit',cur
  self.res=res
  if show:
   for i,val in enumerate(-res.ineqlin.marginals):
    if val<1e-8:continue
    print('f' if i<len(self.fcs) else 'v',round(val,6),[self.t[j] for j in self.seq[i]])
  return 'done',cur,len(self.fcs),len(self.cycs),len(np.unique(np.round(wt,5)))
if __name__=='__main__':
 import sys
 for a in sys.argv[1:]:
  i=abs(int(a));w=Arc(*Cs[i]);print(i,Cs[i],w.F,w.n,len(w.nodes),w.d,flush=True)
  print(i, w.solve(1,int(a)<0),flush=True)
