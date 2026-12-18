from gauge import *
from itertools import combinations
from math import prod
from functools import lru_cache
import pickle,sys

def gen(i):return abs(i)%10
def exp(i):return ((abs(i)//10+1) if abs(i)<30 else 0)*(1 if i>0 else -1)
def flex(R,verbose=False):
 # corners in the same factor with identical predecessor and successor factors match
 V=defaultdict(list)
 for k,w in enumerate(R):
  n=len(w)
  for j,x in enumerate(w):
   a,b=(gen(w[j-1]),gen(x))
   assert a!=b
   V[a,b].append((k,j,1));V[b,a].append((k,j,-1))
 ds=[[] for w in R]
 for (a,b),runs in V.items():
  for k,j,s in runs:
   if s<0:continue
   w=R[k];n=len(w)
   m=0
   for l,h,t in runs:
    if (l,h,t)==(k,j,s):continue
    z=R[l];b0=h if t>0 else h-1
    r=1
    while r<=min(n,len(z)) and (exp(w[(j+r-1)%n])-t*exp(z[(b0+(r-1)*t)%len(z)]))%6==0 and gen(w[(j+r)%n])==gen(z[(b0+r*t)%len(z)]):r+=1
    m=max(m,r)
   ds[k].append((j,m))
 if verbose:print(ds)
 if any(not m for s in ds for j,m in s):return (0,0,0,0)
 if any(m>=len(R[k]) for k,s in enumerate(ds) for j,m in s):return (1,10000,10000,10000)
 mn=20;cost=0;size=0;num=0
 for k,L in enumerate(ds):
  n=len(L);vals=dict(L);h=[0]*n
  for i in range(n):
   counts=0
   def step(j,p):
    nonlocal counts,mn
    if j>i+n:return
    if j==i+n:
     counts+=1
     mn=min(mn,p)
     return
    for a in range(1,vals[j%n]+1):step(j+a,p+1)
   step(i,0);h[i]=counts
  size+=sum(h);num+=max(h)
 return (mn,size,num,sum(m-1 for s in ds for i,m in s))

class Poly:
 def __init__(self,R):
  self.p=6;self.orig=R
  raw={};ix={};flist={};m=0;self.faces=[]
  for k,w in enumerate(R):
   I=tuple(range(m,m+len(w)));m+=len(w)
   self.faces.append(I)
   for i,a in zip(I,w):raw[i]=a;ix[i]=k;flist[i]=I
  self.raw=raw;self.ix=ix
  nx={i:j for f in self.faces for i,j in zip(f,f[1:]+f[:1])}
  pr={i:j for j,i in nx.items()}
  self.turns=turns={i:exp(v) for i,v in raw.items()}
  turns.update({~i:-exp(v) for i,v in raw.items()})
  self.colour=colour={i:gen(v) for i,v in raw.items()}
  colour.update({~i:gen(v) for i,v in raw.items()})
  def flip(z):return tuple(~i for i in z[::-1])
  @lru_cache(None)
  def comp(a,b):
   if len(a)!=len(b):return False
   c=flip(b)
   if any(i==j for i,j in zip(a,c)):return False
   if any(colour[i]!=colour[j] for i,j in zip(a,c)):return False
   return all((turns[i]-turns[j])%6==0 for i,j in zip(a[1:-1],c[1:-1]))
  self.compat=comp
  @lru_cache(None)
  def arc(i,j):
   a=[i]
   while len(a)==1 or i!=j:
    i=nx[i];a.append(i)
   return tuple(a)
  allruns=[arc(i,j) for i in raw for j in flist[i]]
  by=defaultdict(list)
  for a in allruns:
   for u in (a,flip(a)):by[len(u),colour[u[0]],colour[u[-1]]].append(u)
  @lru_cache(None)
  def options(z):return [a for a in by[len(z),colour[z[-1]],colour[z[0]]] if comp(z,a)]
  self.allruns=allruns;self.options=options
  self.C=[];self.F=[];self.arc={};self.pos={};self.nx={};self.pr={};self.f={};n=0
  for h in self.faces:
   for k in range(len(h),0,-1):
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
    if len(z)>2:yield (z,v)
 def desc(self):
  return len(self.F),self.n,self.d,self.numfaces,min(map(len,self.F)),max(map(len,self.F))

def rank(D):
 C=defaultdict(list)
 for i,x in enumerate(D):C[flex(x)].append(i)
 return C
if __name__=='__main__':
 from collections import Counter
 D=list(pickle.load(open('gauge.pkl','rb')))
 C=rank(D)
 print(Counter(k[0] for k in C),Counter(flex(x)[0] for x in D))
 for k in sorted(C,key=lambda k:(-k[0],k[1]))[:12]:
  x=D[C[k][0]]
  print(k,len(C[k]),C[k][0],outR(x),Poly(x).desc())
