import numpy as np
from altgen1 import *
def load(letter):
 return (np.load('mul'+letter+'.npy',mmap_mode='r'),np.load('vars'+letter+'.npy'),np.load('ordgen'+letter+'.npy'))
A,B=load('A'),load('B')
def targets(data,r):
 M,Y,S=data
 u=np.zeros(len(M),np.int32)
 for i in r:u=M[Y[i],u]
 return np.where((S==len(S)) & (u==0))[0].astype(np.int32)
def choices(n,size=216):
 for t in open('keep'+str(n)+str(size)+'.txt'):
  j,*rest=map(int,t.split());w=tuple(rest[:n]);a,b=rest[-2:]
  yield j,w,(a,b)
def inv(w):return tuple(~i for i in w[::-1])
def rr(w):
 v=[]
 for i in w:
  if v and v[-1]==~i:v.pop()
  else:v.append(i)
 return tuple(v)
def cr(w):
 v=rr(w)
 while v and v[0]==~v[-1]:v=v[1:-1]
 return v
def shift(w,k):return tuple((i+k)%6 if i>=0 else ~((~i+k)%6) for i in w)
def subst(w,v):return rr(sum((shift(v,i) if i>=0 else shift(inv(v),~i) for i in w),()))
def sym(w):
 for v in (w,inv(w)):
  for k in range(len(w)):
   u=v[k:]+v[:k]
   for i in range(6):yield shift(u,i)
def dehn(w,r):
 q=[cr(w)];k=(len(r)+1)//2; rules={}
 for u in sym(r):rules.setdefault(u[:k],set()).add(inv(u[k:]))
 for b in q:
  if not b:return True
  if len(b)<k:continue
  for i in range(len(b)):
   u=b[i:]+b[:i]
   for z in rules.get(u[:k],()):
    t=cr(u[k:]+z)
    if t not in q:q.append(t)
 return False
def find(s,r,d=4):
 a,b=s
 T1=targets(A,r)
 T2=targets(B,r)
 T2=T2[T2==np.min(B[1][:6,T2],axis=0)]
 p1=A[1][:,a];p2=B[1][:,b]
 u1,w1=np.array([0]),np.array([0])
 u2,w2=np.array([0]),np.array([0])
 alphabet=tuple(range(-6,6))
 paths=[()]
 m=0
 for k in range(d):
  S=[];a=[];b=[]
  for i in alphabet:
   a.append(A[0][p1[i],u1]);b.append(B[0][p2[i],u2])
   S.extend(t+(i,) for t in paths)
  u1=np.concatenate(a);u2=np.concatenate(b)
  paths=S
  good=np.where(np.isin(u2,T2)&np.isin(u1,T1))[0]
  for j in good:
   t=paths[j]
   if len(rr(t))==len(t):yield t
def tests(r,s,w,d=4):
 for t in find(s,r,d):
  u=cr(subst(r,t))
  ok=dehn(u,w)
  yield t,len(u),ok
ORIG=(-4,5,5,-1,2)
def report(n,size=216):
 for j,w,s in choices(n,size):
  a=list(tests(w,(1,1),ORIG));b=list(tests(ORIG,s,w))
  print(n,j,s,'from',a[:4],'to',b[:4],flush=True)
if __name__=='__main__':
 import sys
 for n in sys.argv[1:]:report(int(n))
