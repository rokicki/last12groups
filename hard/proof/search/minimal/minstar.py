from minrel import *
from itertools import product
class Stars:
 def __init__(self,system):
  self.w=b=system;self.L={}
  for i in b.C:
   self.L[i]=[j for j in b.C if i in b.pre[j] and b.ok(j,i,1)]
 def cycle(self,n):
  b=self.w
  def rec(t,s):
   if len(t)==n:
    if t[0] not in self.L[t[-1]] or s%b.p:return
    if t!=min(rot(z,j) for z in (t,inv(t))for j in range(n)):return
    yield t
    return
   for i in self.L[t[-1]]:
    if i>=t[0]: yield from rec(t+(i,),s+b.v[i])
  for i in b.C:yield from rec((i,),b.v[i])
 def outer(self,t):
  b=self.w
  w=()
  prev=None
  for i in t:
   u=b.cell[i]
   if prev!=None:u=shift(u,val(prev)-val(u[-1]),b.p)
   assert prev==None or prev==~u[-1]
   w=u[1:-1]+w
   if prev==None:first=u[-1]
   prev=u[0]
  assert prev==~first
  cost=sum(b.cost[i]for i in t)
  return cr(w),cost
 def show(self,n):
  b=self.w;c=Counter();kept=[]
  for t in self.cycle(n):
   v,wt=self.outer(t)
   good=b.lib.get(canonical(v),10**6)<wt
   c[len(v),good]+=1
   if not good:kept.append((t,wt,show(v)))
  print(b,n,'total',sum(c.values()),'left',len(kept),c,flush=True)
  return kept
if __name__=='__main__':
 import sys
 for arg in sys.argv[1:]:
  a=Stars(build(arg))
  k=a.show(3)
  print(*k[:14],sep='\n')
