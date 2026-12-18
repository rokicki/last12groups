from high import violations
import numpy as np
from scipy.optimize import linprog
from itertools import product
from check12 import ARCS,BUDGET,TABLE,FACES,compatible
import heapq
def short(unit=1,fixed=0,low=0.001,integral=False,verbose=False):
 nxt={i:j for face in FACES for i,j in zip(face,face[1:]+face[:1])}
 nxt[10]=10
 shift=[1,1,-7,5,1,-7,5,1,-7,5,0]
 idx={}; rb=[]; rhs=[]; bounds=[]; seen=set()
 def var(x,m=-3,M=3):
  if x not in idx:idx[x]=len(idx);bounds.append((m*unit,M*unit))
  return idx[x]
 def bd(v,y,t):
  key=tuple(sorted(v)),tuple(sorted(y)),t
  if key not in seen:rb.append((v,y));rhs.append(t*unit);seen.add(key)
 def can(i,j):
  if i>j:i,j=j,i
  if j==10:return i<10 and len(ARCS[i])==1
  return compatible(ARCS[i],ARCS[j])
 u=[var(i) for i in range(11)]
 for f in FACES:bd([u[i] for i in f],[],len(f)-2)
 if fixed:
  for i in range(10):bounds[i]=(unit*BUDGET[i]/6,)*2
 def w(i,j,t):return var((min(i,j),max(i,j),t),low,3)
 for i in range(11):
  for j in range(i):
   if can(i,j):
    bd([w(i,j,t)for t in range(2)],[u[i],u[j]],0)
    if fixed and i!=10:
     for t in range(2):bounds[w(i,j,t)]=(int(TABLE[i][j][t])*unit/6,)*2
 edges=[];out={}
 for i in range(11):
  for s in [0,1]:
   out[i,s]=[]
   for j in range(11):
    a=i if s else nxt[i];b=j if s else nxt[j]
    if not can(a,b):continue
    e=w(a,b,s)
    out[i,s].append((j,e))
    if i<10 and j<10:
     edges.append((i+10*s,j+10*(1-s),((1-2*s)*shift[i])%24,e))
 E=np.asarray(edges,np.int32)
 adj=var('adj',-1,1)
 z=var('excess',-2,1)
 n=len(idx)
 obj=np.zeros(n);obj[z]=-1
 for it in range(120):
  A=np.zeros((len(rb),n))
  for i,(y,b) in enumerate(rb):
   for j in y:A[i,j]+=1
   for j in b:A[i,j]-=1
  res=linprog(obj,A,rhs,bounds=bounds,integrality=1 if integral else None)
  if not res.success:print("failed",unit,fixed,res.message);return
  x=res.x; n0=len(rb)
  for seq in violations(20,24,4,E,x,unit*2.,20):bd([],seq,-2)
  for f in [0,1]:
   todo=[(0.,10,0,f,())]
   done=set()
   while todo:
    v,i,g,s,path=heapq.heappop(todo)
    if (i,g,s) in done:continue
    done.add((i,g,s))
    for j,e in out[i,s]:
     d=v+max(0,x[e])
     if j==10:
      good=g==12 if s==f else (g*(2*f-1))%24 in (9,21)
      y=[u[10]];b=list(path)+[e]
      if s==f:(y if f==0 else b).append(adj)
      if good:y.append(z)
      goal=-1 if good else .95
      if sum(x[e] for e in y)>sum(x[e] for e in b)+goal*unit+1e-7:bd(y,b,goal)
     else:
      r=(g+(2*s-1)*shift[j])%24
      if (j,r,1-s) not in done:heapq.heappush(todo,(d,j,r,1-s,path+(e,)))
  if len(rb)==n0:break
 else:raise RuntimeError
 print("unit fixed steps excess",unit,fixed,it,round(x[z]/unit,6),"price",x[10],"adj",x[adj])
 if verbose or x[z]>=-1e-6:
  print('budget',x[:11])
  for i in range(10 if fixed else 0,11):print(i,' '.join('/'.join('%.4g'%x[w(i,j,t)] for t in range(2)) if can(i,j) else '--' for j in range(11)))
 return x[z]/unit
if __name__=='__main__':
 for fixed in [1,0]:
  if short(1,fixed,verbose=True)>=-1e-7:
   for n in ([6,12] if fixed else [3,4,5,6,8,10,12]):
    z=short(n,fixed,low=1/n,integral=True)
    if z is not None and z>=-1e-7:break
