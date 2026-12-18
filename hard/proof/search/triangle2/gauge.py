from roots2 import *
from collections import deque,defaultdict
from functools import lru_cache
def news(R):
 seen=set()
 for i,a in enumerate(R):
  for j,b in enumerate(R[:i]):
   for c in fast(a,b):
    for k,z in [(i,a),(j,b)]:
     if len(c)<=len(z)+2:
      L=R[:k]+(c,)+R[k+1:]
      L=tuple(sorted(L))
      if L not in seen:seen.add(L);yield L,('C',i,j,k)
 for j in range(4):
  for mask in range(1<<4):
   if mask&(1<<j):continue
   if mask==0 or bin(mask).count('1')>1:continue
   for t in [11+j,-11-j]:
    s=(t,)
    l=tuple(sorted(canon(sum([(s+(v,)+inv(s)) if mask&(1<<(abs(v)%10-1)) else (v,) for v in a],())) for a in R))
    if l not in seen:seen.add(l);yield l,('T',j,mask,t)
@lru_cache(None)
def fast(a,b):
 return [z for z in combo(a,b) if len(z)<=max(len(a),len(b))+2]
def size(R):return sum(map(len,R))
def outR(R):return ' '.join(map(out,R))
R0=tuple(sorted(getrels(LL)))
def walk(cap=22,lim=10000):
 sol={R0:None}
 q=deque([R0]);best=size(R0)
 while q and len(sol)<lim:
  R=q.popleft()
  for X,m in news(R):
   n=size(X)
   if n>cap or X in sol:continue
   sol[X]=(R,m)
   q.append(X)
   if n<best:best=n;print('min',n,outR(X),len(sol),flush=True)
 return sol
if __name__=='__main__':
 import sys,pickle
 v=walk(int(sys.argv[1]))
 print(len(v),flush=True)
 pickle.dump(v,open('gauge.pkl','wb'))
