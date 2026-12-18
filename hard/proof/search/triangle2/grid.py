from torus import *
from collections import deque
def forms(w):
 for s in (w,inv(w)):
  for i in range(len(s)):
   yield s[i:]+s[:i]
def rules(rel):
 d={}
 for relator in rel:
  for f in forms(relator):
   for l in range(max(len(f)//2-2,2),len(f)+1):d.setdefault(f[:l],set()).add(inv(f[l:]))
 return d
def reach(w,d,ex=0,maxn=200000):
 w=canon(w);q=deque([w]);lis={w};best=len(w)
 while q and len(lis)<maxn:
  w=q.popleft()
  for i in range(len(w)):
   z=w[i:]+w[:i]
   for n in range(2,len(w)+1):
    if z[:n] not in d:continue
    for b in d[z[:n]]:
     u=canon(b+z[n:])
     if u in lis or len(u)>best+ex:continue
     best=min(best,len(u))
     lis.add(u)
     q.append(u)
 return sorted(lis,key=lambda x:(len(x),x))
def block(w):
 R=[w]
 return [canon(shift(w,k)) for k in range(3)]
if __name__=='__main__':
 d0=rules([d*2,B*2])
 for w in block(R):
  for c in range(0,6,2):
   L=reach(w,d0,c,5000)
   print('word',w,c,len(L),len(L[0]),L[:3],flush=True)
