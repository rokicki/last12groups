from high import violations
import numpy as np
from itertools import product
from scipy.optimize import linprog
import sys
from check12 import ARCS,BUDGET,TABLE,FACES,compatible
def build(h=13,m=3,fixed=False,short=True,unit=1,low=.005,show=False):
 # slot i=(tag on incoming arc, tag on outgoing arc, step)
 nx={i:j for f in FACES for i,j in zip(f,f[1:]+f[:1])}
 dim=10
 ext={}
 for j in (range(m,0,-1) if short else [m]):
  ext[j]=list(range(dim,dim+j));dim+=j
 turns=[1,1,-7,5,1,-7,5,1,-7,5]
 corners=[(i,nx[i],turns[i])for i in range(10)]
 for f in ext.values():corners.extend((i,i+1,h) for i in f[:-1])
 ids={};bounds=[];rows=[];rhs=[];seen=set()
 def var(t,l=-3,u=3):
  if t not in ids:ids[t]=len(ids);bounds.append((l*unit,u*unit))
  return ids[t]
 def bd(plus,minus,cap=0):
  key=tuple(sorted(plus)),tuple(sorted(minus)),cap
  if key not in seen:rows.append(key);seen.add(key)
 for f in FACES:bd([var(i) for i in f],[],len(f)-2)
 if fixed:
  for i in range(10):bounds[var(i)]=(unit*BUDGET[i]/6,)*2
 def ok(i,j):
  if i>j:i,j=j,i
  if j>=10:return i<10 and len(ARCS[i])==1
  return compatible(ARCS[i],ARCS[j])
 def w(i,j,b):return var((min(i,j),max(i,j),b),low,3)
 for j in range(1,dim):
  for i in range(j):
   if ok(i,j):
    bd([w(i,j,t) for t in [0,1]],[var(i),var(j)])
    if fixed and j<10:
     for t in (0,1):bounds[w(i,j,t)]=(int(TABLE[i][j][t])*unit/6,)*2
 ends={}
 for j,f in ext.items():
  for b in (0,1):ends[f[-b],b]=var(('end',j,b),0,2)
  if j!=m:bd([var(i) for i in f],[ends[f[0],0],ends[f[-1],1]],j-.05)
 f=ext[m];n=len(ids)
 cost=np.zeros(n)
 for i in f:cost[var(i)]+=1
 for b in (0,1):cost[ends[f[-b],b]]-=1
 # node u with mode = next crossing, 0 initial, 1 terminal
 d=len(corners)
 E=[];out={}
 for b,i in product(range(2),range(d)):
  l=corners[i][1-b];out[i,b]=[]
  for j in range(d):
   r=corners[j][1-b]
   if ok(l,r):
    E.append((i+b*d,j+(1-b)*d,((1-2*b)*corners[i][2])%24,w(l,r,b)))
    out[i,b].append((j,w(l,r,b)))
 E=np.asarray(E,np.int32)
 import heapq
 for z in range(100):
  A=np.zeros((len(rows),n));rhs=[]
  for j,(p,q,k) in enumerate(rows):
   for i in p:A[j,i]+=1
   for i in q:A[j,i]-=1
   rhs.append(k*unit)
  sol=linprog(cost,A,rhs,bounds=bounds,integrality=(1 if unit>1 else None))
  if not sol.success:print('failed',h,m,z,sol.message);return
  x=sol.x;l0=len(rows)
  for seq in violations(2*d,24,4,E,x,2.*unit,20):bd([],seq,-2)
  for (i,b),a in ends.items():
   todo=[(x[w(i,c[1-b],b)],k,1-b,(w(i,c[1-b],b),)) for k,c in enumerate(corners) if ok(i,c[1-b])]
   heapq.heapify(todo);vis=set()
   while todo:
    v,k,u,p=heapq.heappop(todo)
    if (k,u) in vis:continue
    vis.add((k,u))
    r=corners[k][1-u]
    for (j,b2),a2 in ends.items():
     if b2==u and ok(j,r) and v+x[w(j,r,u)]+1e-7<x[a]+x[a2]:bd([a,a2],p+(w(j,r,u),))
    for j,e in out[k,u]:
     if (j,1-u) not in vis:heapq.heappush(todo,(v+x[e],j,1-u,p+(e,)))
  if len(rows)==l0:break
 else:raise ValueError
 print(h,m,'fixed',fixed,'short',short,'net cost',sol.fun/unit,'target at most',m-2,'iters',z)
 if show or sol.fun<=unit*(m-2)+1.e-7:
  print('prices',x[[ids[i] for i in range(dim)]],'ends',[(a,x[t])for a,t in ends.items()])
  for j in range(10 if fixed else 0,dim):
   print(j,' '.join('/'.join('%.5g'%x[w(i,j,t)] for t in range(2)) if ok(i,j) else '--' for i in range(j)))
 return sol.fun/unit,ids,x,ext
if __name__=='__main__':
 for h in [13,9,21,17]:
  for m in [2,3,4]:
   for f in [True,False]:
    build(h,m,f,True)
