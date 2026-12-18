"""Short proofs by cyclic replacement in the free product C3 * C3."""
from triangle import inv,red,norm,z,T
from functools import lru_cache
from heapq import heappush,heappop
from collections import defaultdict,Counter
import sys
A='ab'*6
B='abaB'*6
def initial(k):return norm(z[k]+T+'A'+inv(T))
def cyclic(r):
 return set(v[j:]+v[:j]for v in (r,inv(r))for j in range(len(r)))
def replacement(W,kmin=0):
 L=defaultdict(set)
 for w in W:
  for v in cyclic(w):
   for i in range(max(kmin,1),len(w)+1):
    L[v[:i]].add(inv(v[i:]))
 return L
def adj(r,L,top):
 n=len(r)
 for i in range(n):
  v=r[i:]+r[:i]
  for j in range(1,n+1):
   u=v[:j]
   Q=L.get(u)
   if not Q:break
   for w in Q:
    if j<n and w and v[j]==w[-1].swapcase():continue
    if j<n and w and v[-1]==w[0].swapcase():continue
    if n+len(w)-j>top+2:continue
    a=norm(w+v[j:])
    if len(a)<=top:yield a,(v,u,w)
def ball(r,L,top,limit):
 known={r:None};stack=[(len(r),r)]
 best=len(r)
 while stack and len(known)<limit:
  h,w=heappop(stack)
  for a,k in adj(w,L,top):
   if a in known:continue
   known[a]=w,k
   heappush(stack,(len(a),a))
   if len(a)<best:print('new',len(a),a,'replacing',k,'size',len(known),flush=True);best=len(a)
 return known
def summarize(s):
 print('size',len(s),Counter(map(len,s)),flush=True)
 for w in sorted(s,key=lambda j:(len(j),j))[:3]:print(w,s[w],flush=True)
if __name__=='__main__':
 g=int(sys.argv[1]);slack=int(sys.argv[2]);q=initial(g)
 rules=[A]if g==3 else [A,B]
 print('input',g,q,flush=True)
 R=ball(q,replacement(rules),len(q)+slack,40000)
 summarize(R)
