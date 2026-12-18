from tree import *
from high import LP,violations,_Highs,HighsStatus
import numpy as np,scipy.sparse as sp
from collections import Counter
import time
class Local:
 def __init__(self,R,p=6,merge=True):
  self.p=p;self.R=R
  self.w={};self.F=[];n=0
  self.C=[];self.nx=nx={};self.pr=pr={};self.f=f={};self.v=v={};self.col=c={}
  for w in R:
   a=tuple(range(n,n+len(w)));self.F.append(a);n+=len(a)
   for u,i,j in zip(w,a,a[1:]+a[:1]):
    self.C.extend([i,~i]);self.w[i]=u
    nx[i]=j;nx[~j]=~i;pr[j]=i;pr[~i]=~j
    f[i]=f[~i]=a;v[i]=exp(u);v[~i]=-exp(u)
    c[i]=c[~i]=gen(u)
  self.n=n
  self.nodes=N=[]; self.allow=W=defaultdict(list);self.ends=Y=defaultdict(list);self.out=Z=defaultdict(list)
  self.O=O={};self.J=J={}
  for l,i in product(self.C,repeat=2):
   if c[l]!=c[i] or l==~i:continue
   j=pr[i];k=nx[l]
   for h in range(1, min(len(f[i]),len(f[l]))+1):
    if c[j]!=c[k]:break
    a=l,i,h
    N.append(a);O[a]=(j,k,h);J[a]=(~i,~l,h)
    W[j,h].append(a);Y[i].append(a);Z[l].append(a)
    if not merge or (v[j]+v[k])%p:break
    j=pr[j];k=nx[k]
  assert all(u in O for u in O.values())
  self.minlen=3 if merge else 2
  self.ix=I={a:i for i,a in enumerate(N)}
  self.T=T={};self.t=[];self.edges=[]
  self.pre=defaultdict(list);self.post=defaultdict(list)
  for i in range(n):
   for a,b in product(Y[i],Z[i]):
    if a[2]+b[2]>len(f[i]):continue
    j=len(self.t);self.t.append((a,b));T[a,b]=T[J[b],J[a]]=j
  for (a,b),j in T.items():
   self.edges.append((I[a],I[b],v[b[0]]%p,j))
   self.pre[b].append(a);self.post[a].append(b)
  self.d=len(self.t)
  self.tiles=[];self.numfaces=0
  for face in self.F:
   for k in range(len(face),0,-1):
    for l in combinations(face,k):
     L=[W[i,(j-i)%len(face) or len(face)] for i,j in zip(l,l[1:]+l[:1])]
     nprod=prod(map(len,L))
     if nprod:
      self.numfaces+=nprod; self.tiles.append(L)
 def facecodes(self):
  for L in self.tiles:
   if len(L)==1:raise ValueError('monogon')
   for z in product(*L):
    yield tuple(self.T[a,self.O[b]]+1 for a,b in zip(z,z[1:]+z[:1]))
 def desc(self):return len(self.nodes),self.d,len(self.tiles),self.numfaces,min(map(len,self.tiles))
def de(D,i,j):
 return [trees[j].expand(w) for w in D[i]]
if __name__=='__main__':
 D=list(pickle.load(open('gauge.pkl','rb')))
 for i,j in [(8291,1),(8186,4),(3214,2),(5,1),(0,2),(3214,16)]:
  p=Local(de(D,i,j));print(i,j,p.desc(),max([a[2] for a in p.nodes]))
