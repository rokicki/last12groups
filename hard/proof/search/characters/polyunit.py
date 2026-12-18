"""Polynomial necessary conditions on two determinant-one matrices, with exact row operations."""
from collections import Counter,deque
from functools import lru_cache
from itertools import product
import sys, math
# (degree, deg x, deg y, deg z) in base 64
D=64**3
X,Y,Z=[D+64**i for i in (2,1,0)]
def add(p,q,m=1,delta=0):
 r=p.copy()
 for j,a in q.items():
  i=j+delta
  b=r.get(i,0)+m*a
  if b:r[i]=b
  elif i in r:del r[i]
 return r
def times(p,a):return {i+a:b for i,b in p.items()}
def neg(p):return {i:-b for i,b in p.items()}
def inv(w):return tuple(-i for i in w[::-1])
@lru_cache(None)
def mat(w):
 if not w:return ({0:1},{},{},{})
 p,q,r,t=u=mat(w[:-1]);i=w[-1]
 if abs(i)==1:
  # YX=(c-ab)I+bX+aY-XY, XYX=cX+Y-bI.
  v=(add(add(add(neg(q),r,1,Z),r,-1,X+Y),t,-1,Y),
     add(add(add(p,q,1,X),r,1,Y),t,1,Z),
     add(t,r,1,X),neg(r))
 else:
  v=neg(r),neg(t),add(p,r,1,Y),add(q,t,1,Y)
 if i>0:return v
 return tuple(add(neg(k),j,1,X if i==-1 else Y)for j,k in zip(u,v))
def eqs(W,off=0,epsilon=None):
 ans=[]
 for j,w in enumerate(W):
  for i in range(len(w)):
   v=w[i:]+w[:i]
   for k in set([len(w)//2-off,(len(w)+1)//2+off]):
    A=mat(v[:k]);B=mat(inv(v[k:]))
    if epsilon is not None:
     for p,q in zip(A,B):
      z=add(p,q,-epsilon[j])
      if z:ans.append(z)
    else:
     # projective relator, trace-free coefficients of the whole word
     if k!=len(w)//2-off:continue
     ans.extend(t for t in mat(v)[1:] if t)
 return ans
def size(p):return sum(i.bit_length()for i in p.values())
def reduce(L,top=10,verbose=True):
 # In each row eliminate higher columns over Z. An intermediate row
 # record at leading coefficient d keeps its sign positive.
 B={};n=0
 def addrow(p):
  nonlocal n
  n+=1
  if not p:return
  p=dict(p)
  while p:
   m=max(p);a=p[m]
   if a<0:p=neg(p);a=-a
   if m not in B:
    B[m]=p;break
   q=B[m];b=q[m]
   if a<b or a==b and size(p)<size(q):
    B[m]=p;p=q;q=B[m];a,b=b,a
   p=add(p,q,-((a+b//2)//b))
   if size(p)>1000000:raise ValueError('large coefficients')
 def tidy():
  for m in sorted(B):
   p=B[m]
   for k in sorted((j for j in B if j<m),reverse=True):
    a=p.get(k,0)
    if not a:continue
    b=B[k][k]
    c=(a+b//2)//b
    if c:p=add(p,B[k],-c)
   B[m]=p
 L.sort(key=lambda p:(max(p),size(p)))
 for p in L:addrow(p)
 for i in range(24):
  tidy()
  if verbose:print('step',i,'rows',n,'pivots',len(B),'height',max((max(abs(b)for b in p.values()).bit_length()for p in B.values()),default=0),'constant',str(B.get(0,''))[:85],flush=True)
  if 0 in B and B[0][0]==1:return True
  more=[]
  for j in sorted(B):
   if j//D>=top:continue
   for a in X,Y,Z:more.append(times(B[j],a))
  before=B.copy()
  for p in more:addrow(p)
  if B==before:return False
 return False
def gets(n):
 R=[tuple(map(int,s.split()))for s in open('char'+n+'.txt').read().splitlines()[1:]]
 assert max(abs(i) for r in R for i in r)==2
 return R
if __name__=='__main__':
 for n in sys.argv[1:]:
  W=gets(n)
  print(n,[[w.count(i)-w.count(-i) for i in [1,2]]for w in W])
  P=eqs(W,epsilon=[1]*len(W));print('input',len(P),'degree',max(max(q) for q in P)//D)
  print('result',reduce(P,12),flush=True)
