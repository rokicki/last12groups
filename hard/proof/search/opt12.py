from small12 import *
import itertools as it
from scipy.optimize import linprog
import numpy as np
from collections import defaultdict
def costs(w,cap=12):
 # generate violations via 2-phased walks
 W=np.full((10,6,10),10000,dtype=int)
 for i in range(10):W[i,0,i]=0
 T=np.full((2,10,10),10000,dtype=int)
 for i,j in product(range(10),repeat=2):
  if can(i,j): T[0,i,j]=w[0,i,j];T[1,pr[i],pr[j]]=w[1,i,j]
 path=[]; t=0
 for n in range(1,250):
  con=W[...,None]+T[(n-1)%2,:,:]
  path.append(con.argmin(axis=-2))
  W=np.stack([np.roll(con[:,:,:,j].min(axis=-1),turn[j]*(-1)**n,axis=1) for j in range(10)],axis=2)
  if n%2==0 and n>=4:
   for i in range(10):
    if W[i,0,i]>=cap:continue
    j=i; a=0;d=[]
    for k in reversed(range(n)):
     a=(a-turn[j]*(-1)**(k+1))%6;prev=path[k][i,a,j]
     d.append((k%2,pr.index(prev),pr.index(j)) if k%2==1 else (0,prev,j));j=prev
    assert j==i and a==0
    yield d
  if W.min()>=cap:break
 else: raise ValueError('too long')
def opt(mode):
 idx={}; A=[]
 def var(key):
  if key not in idx:idx[key]=len(idx)
  return idx[key]
 edges=[(i,j) for i in range(10) for j in range(i) if can(i,j)]
 for i,j in edges:
  s=var(('end',i,j))
  q=var(('start',i,j))
  A.append(([s,q],[var(('u',i)),var(('u',j))],0))
 for f in range(3):A.append(([var(('u',j)) for j in range(10) if faces[j]==f],[],12 if f==0 else 6))
 u=var('min');n=len(idx)
 def edge(e,i,j):return var((['end','start'][e],max(i,j),min(i,j)))
 for i,j in edges:
  for e in [0,1]:A.append(([u],[edge(e,i,j)],0))
 if mode=='unif':
  for f in range(3):
   for i in range(10):
    if faces[i]==f:A.append(([var(('u',i))],[],3 if f==0 else 2))
 if mode=='same':
  for i,j in edges:
   A.append(([edge(0,i,j)],[edge(1,i,j)],0));A.append(([edge(1,i,j)],[edge(0,i,j)],0))
 bounds=[(0,20)]*n
 for i in range(10):bounds[var(('u',i))]=(-10,20)
 bounds[u]=(1,3)
 for step in range(150):
  B=np.zeros((len(A),n));rhs=[]
  for h,(l,r,k) in enumerate(A):
   for j in l:B[h,j]+=1
   for j in r:B[h,j]-=1
   rhs.append(k)
  res=linprog([0]*(n-1)+[-1],B,rhs,bounds=bounds,integrality=1,options={'time_limit':10})
  if not res.success:print('fail',res.status);return
  x=np.rint(res.x).astype(int)
  w={(k,i,j):x[edge(k,i,j)] for i,j in product(range(10),repeat=2) if can(i,j) for k in [0,1]}
  C=list(costs(w));print(step,len(A),x[-1],len(C),flush=True)
  if not C:break
  for cyc in C:A.append(([],[edge(*entry) for entry in cyc],-12))
 for i in range(10):print(i,x[var(('u',i))],' '.join(f'{w[1,i,j]}{w[0,i,j]}' if can(i,j) else '--' for j in range(10)))
if __name__=='__main__':
 for mode in ['unif','same','none']:opt(mode)
