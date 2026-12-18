from basis5 import *
from itertools import product,combinations
from math import prod
from functools import lru_cache
class Multi:
 def __init__(self,R,p=12,exp=3,restrictions=None,turn_index=False,min_arcs=2):
  self.p=p
  m=0;self.faces=[]
  self.orig=R
  raw={};ix={};flist={}
  for k,w in enumerate(R):
   I=tuple(range(m,m+len(w)))
   self.faces.append(I);m+=len(w)
   for i,a in zip(I,w):raw[i]=a;ix[i]=k;flist[i]=I
  self.raw=raw;self.ix=ix
  nx={i:j for f in self.faces for i,j in zip(f,f[1:]+f[:1])}
  pr={i:j for j,i in nx.items()}
  rr={**raw,**{~i:~a for i,a in raw.items()}}
  start={i:v if v>=0 else ~v+exp for i,v in rr.items()}
  end={i: start[~i] for i in rr}
  sign={i:1 if rr[i]>=0 else -1 for i in rr}
  val={i:(start[nx[i]]-end[i])%p for i in raw}
  turns={**val,**{~i:-v for i,v in val.items()}}
  self.turns=turns
  self.sign=sign
  def flip(z):return tuple(~i for i in z[::-1])
  @lru_cache(None)
  def comp(a,b):
   if len(a)!=len(b):return False
   c=flip(b)
   if any(i==j or sign[i]!=sign[j] for i,j in zip(a,c)):return False
   if len({(start[i]-start[j])%p for i,j in zip(a,c)})>1:return False
   if restrictions and not restrictions(a,b):return False
   return True
  self.compat=comp
  @lru_cache(None)
  def arc(i,j):
   a=[]
   while not a or i!=j:
    i=nx[i];a.append(i)
   return tuple(a)
  allruns=[arc(i,j) for i in raw for j in flist[i]]
  @lru_cache(None)
  def options(z):return [a for w in allruns for a in (w,flip(w)) if comp(z,a)]
  self.allruns=allruns;self.options=options
  self.C=[];self.F=[];self.arc={};self.pos={};self.nx={};self.pr={};self.f={};n=0
  for h in self.faces:
   for k in range(len(h),min_arcs-1,-1):
    for s in combinations(h,k):
     aa=[arc(x,y) for x,y in zip(s[-1:]+s[:-1],s)]
     if not all(options(z) for z in aa):continue
     ff=tuple(range(n,n+k));n+=k;self.F.append(ff)
     for i,u in enumerate(ff):
      self.pos[u]=s[i];self.pos[~u]=~s[i]
      self.f[u]=self.f[~u]=ff
      self.C.extend((u,~u))
      self.nx[u]=v=ff[(i+1)%k];self.nx[~v]=~u
      self.pr[v]=u;self.pr[~u]=~v
      self.arc[u]=aa[i];self.arc[~u]=flip(aa[(i+1)%k])
  self.n=n;self.v={i:turns[self.pos[i]] for i in self.C}
  self.pre={i:[j for j in self.C if comp(self.arc[i],self.arc[self.nx[j]])] for i in self.C}
  self.post={i:[j for j in self.C if i in self.pre[j]] for i in self.C}
  self.d=sum(len(self.pre[i])*len(self.post[i]) for i in range(self.n))
  self.nodes=[(l,i) for i in self.C for l in self.pre[i]]
  self.numfaces=sum(prod(len(self.pre[i]) for i in f) for f in self.F)
  self.minlen=3
 def setup(self):
  self.T=T={};self.t=[]
  for i in range(self.n):
   for l,r in product(self.pre[i],self.post[i]):
    T[l,i,r]=T[~r,~i,~l]=len(self.t);self.t.append((l,i,r))
  self.d=len(self.t)
  self.ixnode=ix={a:i for i,a in enumerate(self.nodes)}
  self.edges=[(ix[l,i],ix[i,r],self.v[i]%self.p,k) for (l,i,r),k in T.items()]
  return self
 def overlaps(self):
  for z in self.allruns:
   for v in self.options(z):
    if len(z)>1:yield (z,v)
 def desc(self):
  return len(self.F),self.n,self.d,self.numfaces,min(map(len,self.F)),max(map(len,self.F))
bases=[(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(4,5),(0,6),(2,6),(5,6),(0,7)]
if __name__=='__main__':
 for a,b in bases:
  M=Multi([A[a],A[b]])
  print(a,b,M.desc(),list(M.overlaps())[:5])
