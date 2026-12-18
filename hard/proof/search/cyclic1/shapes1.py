from words1 import *
from collections import Counter
def shapes(w):
 m=len(w)
 Z=set(sym(w)); assert len(Z)==12*m
 from collections import Counter
 sizes=[max(k for k in range(m+1)if sum(v[:k]==z[:k] for v in Z)>1) for z in [w[i:]+w[:i]for i in range(m)]]
 for t in range(1,1<<m):
  u=[i for i in range(m) if t>>i&1]
  if all(((j-i-1)%m+1)<=sizes[i] for i,j in zip(u,u[1:]+u[:1])):yield u
if __name__=='__main__':
 for n in 5,7,9:
  for j,w,s in choices(n):
   H=Counter(map(len,shapes(w)))
   print(n,j,s,rel(cyc(w)),'min',min(H),'total',sum(H.values()),dict(H))
