import itertools as it
import numpy as np
from scipy.optimize import linprog
import scipy.sparse as sp
from collections import defaultdict
Cs={1:(3,'ababbbaBB'),2:(3,'ababbbbaB'),5:(3,'abaBBaBBB'),12:(6,'bbbbbbaaaBAAbA' if 0 else 'bbbAAb a'),21:(4,'ababABBB'),51:(6,'bbbaBaA' if 0 else 'bbbaaBa'),9:(9,'AAAbabb'),20:(4,'ababbABB'),16:(4,'ababbaBB'),11:(3,'abAbbbaB'),6:(3,'abaBBBBBB'),13:(4,'AABABaBB'),14:(4,'aabaBabb'),15:(4,'AABBABaB'),18:(4,'ababAbbb'),19:(4,'ababbbAB'),22:(4,'abaBABBB'),10:(3,'abAbbbABB'),7:(3,'ababAbbaB'),17:(4,'ababbbaB'),65:(6,'bbbaa b a'),66:(6,'bbbaaa b a'),67:(5,'bbbaa b a'),52:(3,'ABBBBABBBaB')}
class Weight:
 def __init__(self,p,r):
  self.p=p
  r=r.replace(' ','')
  while r[0] in 'aA': r=r[1:]+r[:1]
  b=[];v=[]
  for c in r:
   if c in 'aA': v[-1]+=1 if c=='a' else -1
   else: b.append(1 if c=='b' else -1); v.append(0)
  # i -> edge i, corner following edge i, outgoing edge goes to end; ~i inverse corner, between inverse of i+1 & inverse of i
  m=self.m=len(b); C=self.C=list(range(-m,m))
  self.nx=nx={i:((i+1)%m if i>=0 else ~((~i-1)%m)) for i in C}
  self.pr=pr={i:j for j,i in nx.items()}
  self.b=b={i:b[i] if i>=0 else -b[nx[~i]] for i in C}
  self.v=v={i:v[i] if i>=0 else -v[~i] for i in C}
  # aligned vertex link [l, i, r] means preceding corner l's outgoing edge is glued to i's incoming edge. l must not be ~i
  self.pre=pre={i:[l for l in C if b[nx[l]]==-b[i] and l!=~i] for i in C}
  self.post=post={i:[l for l in C if i in pre[l]] for i in C}
  # mirror l,i,r -> ~r,~i,~l
  self.T=T={}; self.t=[]
  for i in range(m):
   for l,r in it.product(pre[i],post[i]): T[l,i,r]=T[~r,~i,~l]=len(self.t);self.t.append((l,i,r))
  self.n=len(self.t)
 def faces(self):
  C=self.C; m=self.m; nx=self.nx; pr=self.pr
  for nbr in it.product(*[self.pre[i] for i in range(m)]):
   # neighbor corner l at i, neighbor corner after l at i-1
   yield [self.T[nbr[i],i,nx[nbr[nx[i]]]] for i in range(m)]
 def graph(self):
  nodes=[(l,i) for i in self.C for l in self.pre[i]]
  ix={a:i for i,a in enumerate(nodes)}
  return nodes,[(ix[l,i],ix[i,r],self.v[i]%self.p,k) for (l,i,r),k in self.T.items()]
 def cycles(self,wt,cap=2-1e-7):
  nodes,edges=self.graph()
  p=self.p; V=len(nodes)
  # shortest path, one outgoing choice per triple, offset lifted. All costs nonnegative.
  dist=np.full((V,V*p),100.); dist[np.arange(V),np.arange(V)*p]=0.
  E=[(a,b,wt[k],k) for a,b,v,k in edges for a,b in [(a*p+i,b*p+(i+v)%p) for i in range(p)]]
  adj=defaultdict(list)
  for a,b,w,k in E: adj[a].append((b,w,k))
  import heapq
  for start in range(0,V*p,p):
   heap=[(0,start,())]; seen=set()
   while heap:
    d,u,path=heapq.heappop(heap)
    if u in seen:continue
    seen.add(u)
    for v,w,k in adj[u]:
     val=d+max(0,w)
     if val>=cap:continue
     if v==start:yield path+(k,)
     if v not in seen:heapq.heappush(heap,(val,v,path+(k,)))
 def solve(self,dbg=0,show=False):
  m=self.m;n=self.n
  faces=list(self.faces()); k=len(faces)
  # generate as needed
  last=set(); cycles=[]; lp=None
  faceinds=np.array(faces)
  fidx=set([0])
  for step in range(200):
   fseq=sorted(fidx)
   rows=[];cols=[];data=[]
   for i,j in enumerate(fseq):
    for a in faces[j]:rows.append(i);cols.append(a);data.append(1)
   for i,cyc in enumerate(cycles,len(fidx)):
    for a in cyc:rows.append(i);cols.append(a);data.append(-1)
    rows.append(i);cols.append(n);data.append(1)
   A=sp.coo_matrix((data,(rows,cols)),shape=(len(fidx)+len(cycles),n+1)).tocsr()
   res=linprog([0]*n+[-1],A,[m-2]*len(fidx)+[0]*len(cycles),bounds=[(0,2)]*n+[(0,2)])
   if not res.success: raise RuntimeError(res.message)
   cur=res.x[-1]
   if dbg:print(step,cur,len(fidx),len(cycles),flush=True)
   if cur<2-1e-7 and not show:return 'fail',cur,len(fidx),len(cycles)
   wt=res.x[:-1]
   bad=wt[faceinds].sum(axis=1)-(m-2)
   o=np.where(bad>1.e-7)[0]
   c=0
   for cyc in self.cycles(wt,cur-1.e-7):
    key=tuple(sorted(cyc))
    if key in last:continue
    last.add(key);cycles.append(cyc);c+=1
   if not c and not len(o):break
   if len(o)>1000:o=o[np.argpartition(bad[o],-1000)[-1000:]]
   fidx.update(o)
  else: return 'limit',cur
  if show:
   for i,val in enumerate(-res.ineqlin.marginals):
    if val<1e-9:continue
    isface=i<len(fseq)
    tt=[self.t[j] for j in (faces[fseq[i]] if isface else cycles[i-len(fseq)])]
    print('f' if isface else 'v',round(val,6),tt)
  return 'done',cur,len(fidx),len(cycles), np.unique(np.round(wt,5))
if __name__=='__main__':
 import sys
 for a in sys.argv[1:]:
  i=abs(int(a));w=Weight(*Cs[i]);print(i, Cs[i],w.solve(False,int(a)<0),flush=True)
