from euclid2 import *
from functools import lru_cache
from heapq import heappop,heappush
import sys
# w=(r^e0,h0,r^e1,h1,...) reduced, h not in {1,d}
def trans(h,u,v):
 if u:h=d*h
 if v:h=h*d
 return h
def rrot(w,i):return w[i:]+w[:i]
def invw(w):return tuple(3-j if isinstance(j,int)else ~j for j in w[::-1])
def std(w,start):
 S=[w[0]]
 h=start
 for j in range(1,len(w)-1,2):
  v0=trans(w[j],h,0);v1=v0*d
  h=int(v1<v0)
  S.extend([min(v0,v1),w[j+1]])
 S.append(trans(w[-1],h,start))
 return tuple(S)
def canonical(w):
 a=tuple(cr(w))
 if len(a)<2 or d in a:raise AssertionError(str(a))
 return min(std(rrot(b,i),j)for b in (a,rrot(invw(a),1))for i in range(0,len(a),2) if b[i]==1 for j in [0,1])
u=d*~p
def adj(w):
 for i in range(0,len(w),2):
  g=rrot(w,i)
  h=~u if g[0]==1 else u
  for a in [0,1]:
   z=trans(h,a,0),3-g[0],h,3-g[0],trans(h,0,a)
   q=cr(z+g[1:])
   if len(q)<2 or d in q:print('SHORT',q);continue
   yield canonical(q), (i,a)
dic={one:''}
def grow(m):
 for v in list(dic):
  if len(dic[v])>=m:continue
  for g,c in [(p,'p'),(~p,'P'),(d,'d')]:
   dic.setdefault(v*g,dic[v]+c)
for j in range(20):grow(j+1)
def display(h):return dic.get(h,str(h))
def pretty(w):
 return ''.join(('r'if h==1 else 'R')if isinstance(h,int)else display(h)for h in w)
def pref(h):
 return min(len(display(h)),len(display(h*d)),len(display(d*h)),len(display(d*h*d)))
def score(w):
 return len(w),sum(pref(h)for h in w[1::2]),len(pretty(w))
def ball(r,top=22,limit=10000):
 heap=[(len(r),r)]
 known={r:None}
 small=len(r)
 while heap and len(known)<limit:
  _,s=heappop(heap)
  for q,t in adj(s):
   if len(q)<=top and q not in known:
    known[q]=(s,t)
    if len(q)<small:small=len(q);print('shorter',len(q),pretty(q),len(known),flush=True)
    heappush(heap,(len(q),q))
 return known
if __name__=='__main__':
 a=canonical(rel(initial(4)))
 b=canonical(rel(W))
 print('orig',a,pretty(a),len(a))
 print('2nd ',b,pretty(b),len(b))
 from collections import Counter
 z=ball(a,int(sys.argv[1]),int(sys.argv[2]))
 print(len(z),Counter(map(len,z)),b in z)
 for w in sorted(z,key=score)[:8]:print(score(w),pretty(w))
