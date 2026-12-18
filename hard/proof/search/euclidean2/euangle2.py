"""Relative polygons over E *_{<d>} C6 with a twist of order two."""
from euwords2 import *
from collections import defaultdict,Counter
from itertools import product
import numpy as np
def bit(i):return one if i==0 else d
def jump(x,y,e):
 # At a degree-two vertex x d^f y d^e = 1.
 if isinstance(x,int):
  assert isinstance(y,int)
  return e if x+y==3 else None
 t=~x*bit(e)*~y
 return 0 if t==one else 1 if t==d else None
def inverse(x):
 return 3-x if isinstance(x,int)else ~x
class Diag:
 def __init__(self,R,trip=True):
  self.h=h={};self.base=base=[];self.nx=nx={}
  self.slot=slot={};self.cell={}
  for k,w in enumerate(R):
   n=len(h)//2;f=tuple(range(n,n+len(w)));base.append(f)
   for j,i in enumerate(f):
    h[i]=w[j];h[~i]=inverse(w[j])
    l=f[(j+1)%len(w)]
    nx[i]=l;nx[~l]=~i
    slot[i]=i if not trip or k else j%2
    slot[~i]=~slot[i]
    self.cell[i]=self.cell[~i]=f
  pr=self.pr={j:i for i,j in nx.items()}
  self.end=end={};self.prev=prev=defaultdict(list)
  self.out=out=defaultdict(list);self.arcs=arcs=defaultdict(set)
  self.of=of=defaultdict(list)
  self.C=C=sorted(h)
  for l,i in product(C,repeat=2):
   if type(h[l])!=type(h[i]):continue
   for e in range(2):
    j=i;r=l;z=e
    for k in range(1,9*max(map(len,R))+1):
     if z==0 and slot[r]==~slot[j]:break
     j=pr[j];r=nx[r]
     if k>=len(self.cell[l]) or k>=len(self.cell[i]):
      print('full side',l,i,k,e)
     t=(l,i,k,e)
     end[t]=(j,r,k,z)
     z=jump(h[r],h[j],z)
     if z is None:break
    else:raise RuntimeError("arc unbounded")
  # Remove arcs that leave no free boundary on one of the two incident faces.
  # Only for experiments once the absence of a full arc has been checked.
  for t,s in end.items():
   l,i,k,e=t
   assert end[s]==t
   assert (s[1],s[0])==(~end[~i,~l,k,e][0],~end[~i,~l,k,e][1])
   assert end[~i,~l,k,e][3]==s[3]
   prev[i].append(t);out[l].append(t);arcs[i].add(k);of[i,k].append(t)
  self.faces=faces=[]
  for u0,f in enumerate(base):
   F=[]
   for m in range(2,len(f)+1):
    from itertools import combinations
    for g in combinations(f,m):
     L=tuple((v-t-1)%len(f)+1 for t,v in zip(g[-1:]+g[:-1],g))
     if all((j,l) in of for j,l in zip(g,L)):F.append((g,L))
   faces.append(F)
 def summary(self):
  print('n',len(self.C),'arcs',len(self.end),'hist',Counter(t[2] for t in self.end),'corners',sum(len(self.prev[i])*len(self.out[i])for i in self.C)//2)
  for f,F in zip(self.base,self.faces):
   print('lens',[(i,max(self.arcs[i]))for i in f],'shapes',len(F),Counter(len(g) for g,h in F))
def possibilities(verbose=False):
 a=canonical(rel(initial(4)))
 Z=ball(a,18,1400)
 small=sorted(Z,key=score)
 return [s for s in small if len(s)<=14]
def make(i):
 if i==-1:return Diag([(1,u)*3])
 v=possibilities()[i]
 return Diag([(1,u)*3,v])
if __name__=='__main__':
 for i in map(int,sys.argv[1:]):make(i).summary()
