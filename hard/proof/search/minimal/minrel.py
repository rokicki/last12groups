"""Relations with cyclic symmetry. Reject common arcs whose two-face filling is too expensive."""
from collections import defaultdict,Counter
from functools import lru_cache
from itertools import product
def inv(w):return tuple(~i for i in reversed(w))
def free(w):
 s=[]
 for i in w:
  if s and s[-1]==~i:s.pop()
  else:s.append(i)
 return tuple(s)
def cr(w):
 w=free(w)
 while w and w[0]==~w[-1]:w=w[1:-1]
 return w
def rot(w,i):return w[i:]+w[:i]
def canonical(w):
 w=cr(w)
 return min((rot(z,i) for z in (w,inv(w)) for i in range(len(w))),default=())
def sym(w):
 return {rot(z,i) for z in (w,inv(w)) for i in range(len(w))}
def val(x):return x if x>=0 else ~x
def shift1(i,k,m=6):
 x=val(i);j=(x//m)*m+(x+k)%m
 return j if i>=0 else ~j
def shift(w,k,m=6):return tuple(shift1(i,k,m)for i in w)
def word(s):return tuple(ord(x)-97 if x.islower() else ~(ord(x)-65) for x in s)
def show(w):return ''.join(chr(97+i)if i>=0 else chr(65+~i)for i in w)
# R_i, A_i, B_i. Each is trivial in the square presentation.
XR=(0,0,-2,3,-5)
XA=(0,4,-4,-5)
XB=(0,0,0,-2,-5)
YR=(0,3,0,-5,-2)
YT=(0,2,4)
def split(w,h=2):
 # Generators indexed by parity, then by exponent of the order-three shift.
 def cv(j):
  x=val(j);i=(x%h)*(6//h)+x//h
  return i if j>=0 else ~i
 return tuple(map(cv,w))
def example(tag):
 if tag in {'R','A','B','RA','RB','AB','RAB'}:
  return 6,[{'R':XR,'A':XA,'B':XB}[t]for t in tag]
 if tag.startswith('S'):
  return 3,[split(shift({'R':XR,'A':XA,'B':XB}[c.upper()],0 if c.isupper() else 3))for c in tag[1:]]
 if tag=='Y':return 6,[YR]
 if tag=='YT':return 6,[YR,YT]
 if tag.startswith('W'):
  w,v=word('aaaBCbC'),word('CABaCaaba')
  if tag=='W':return 3,[w,v]
  return 1,[shift(w if i=='r' else v,j,3)for j,i in enumerate(tag[1:])]
 if tag=='T':return 3,[word('aaaBCbC')]
 if tag=='Q':return 3,[word('CABaCaaba')]
 if tag=='5':return 12,[word('adgK')]
 if tag=='2':return 3,[word('abbbbC')]
 raise KeyError(tag)
class System:
 def __init__(self,m,words,costs,level=2):
  self.p=m;self.words=words;self.costs=costs;self.level=level
  assert len(words)==len(costs)
  self.m=max(map(len,words))
  self.C=[];self.base=[]
  self.nx={};self.b={};self.v={};self.at={};self.orbit={};self.cost={}
  self.map={};self.period={}
  self.lib={():0}
  for index,w in enumerate(words):
   assert w==cr(w)
   f=tuple(range(len(self.C)//2,len(self.C)//2+len(w)));self.base.append(f)
   for u,g in enumerate(f):
    self.nx[g]=h=f[(u+1)%len(w)];self.nx[~h]=~g
    self.C.extend([g,~g]);i=w[u];j=w[(u+1)%len(w)]
    self.at[g]=i;self.at[~g]=~j
    for a in g,~g:
     x=val(self.at[a])//m
     self.b[a]=x if self.at[a]>=0 else ~x
     self.orbit[a]=index;self.cost[a]=costs[index]
    self.v[g]=(val(j)-val(i))%m;self.v[~g]=-self.v[g]
   for h in range(m):
    u=shift(w,h,m);c=canonical(u)
    self.lib[c]=min(self.lib.get(c,10**8),costs[index])
    for i,j in zip(f,u):
     edge=(index,h,j)
     self.map[index,h,i]=j
   # A periodic cell has duplicate rotations and must be treated separately.
   self.period[index]=min(k for k in range(1,m+1)if canonical(shift(w,k,m))==canonical(w))
  self.pr={j:i for i,j in self.nx.items()}
  self.pre={i:[l for l in self.C if self.b[self.nx[l]]==~self.b[i] and l!=~i] for i in self.C}
  self.cell={}
  for i in self.C:
   a=self.nx[i];w=[]
   while True:
    w.append(self.at[a])
    if a==i:break
    a=self.nx[a]
   self.cell[i]=tuple(w)
  if level>=2:self.extend()
  self.count=Counter()
 def extend(self):
  # All products of two cells whose boundary freely cancels along a common edge.
  one=list(self.lib.items())[1:]
  pos=defaultdict(list)
  for u,a in one:
   for v in sym(u):pos[v[0]].append((v,a))
  for j in pos:
   for u,a in pos[j]:
    for v,b in pos[j]:
     if a+b>=self.lib.get(canonical(inv(u)+v),10**8):continue
     self.lib[canonical(inv(u)+v)]=a+b
 def ok(self,i,l,n):
  # i ends the incoming arc and l begins the opposing arc.
  # Align both words at this vertex in the cyclic cover.
  v=self.cell[i];u=self.cell[l]
  t=val(v[-1])-val(u[0]);u=shift(u,t,self.p)
  assert inv(v[-n:])==u[:n]
  if u==inv(v):return False
  bound=self.cost[i]+self.cost[l]
  key=canonical(v+u)
  if self.level and self.lib.get(key,10**8)<bound:
   self.count[n,'forbidden']+=1
   return False
  self.count[n,'keep']+=1
  return True
 def __str__(self):return ','.join(show(w)for w in self.words)
def build(tag,prices=None,level=2):
 m,w=example(tag)
 if prices is None:prices=[len(u)-2 for u in w]
 return System(m,w,prices,level)
if __name__=='__main__':
 from mincore import Minimal
 import sys
 for tag in sys.argv[1:]:
  b=build(tag);q=Minimal(b.p,b)
  print(tag,str(b),b.period,Counter(map(len,[f for f,k in q.F])),q.m,q.N,b.count,flush=True)
