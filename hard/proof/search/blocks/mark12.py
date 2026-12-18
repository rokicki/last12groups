from high import violations
import numpy as np
from scipy.optimize import linprog
from itertools import product
from check12 import ARCS,FACES,compatible,OFFSETS
import heapq
def short(P=9,unit=1,mixed=True,full=False,low=0.001,integral=False,verbose=False):
 K=10*P
 nxt={i+10*s:j+10*s for s in range(P)for face in FACES for i,j in zip(face,face[1:]+face[:1])}
 nxt[K]=K
 shift=[1,1,-7,5,1,-7,5,1,-7,5]*P+[0]
 idx={};rb=[];rhs=[];bounds=[];seen=set()
 def var(x,m=-3,M=3):
  if x not in idx:idx[x]=len(idx);bounds.append((m*unit,M*unit))
  return idx[x]
 def bd(v,y,t):
  key=tuple(sorted(v)),tuple(sorted(y)),t
  if key not in seen:rb.append((v,y));rhs.append(t*unit);seen.add(key)
 def label(i):
  if i==K:return (0,0)
  r,j=i//10%3,i//30
  h=ARCS[i%10][0]
  for d in OFFSETS[:h]:
   g,t=divmod(r+d,3)
   if t:j+=(-1)**g
  g,t=divmod(r+OFFSETS[h],3)
  return t,int(j*(-1)**g)%3
 def can(i,j):
  if i>j:i,j=j,i
  if label(i)!=label(j):return False
  if j==K:return i<K and len(ARCS[i%10])==1
  return compatible(ARCS[i%10],ARCS[j%10])
 u=[var(i) for i in range(K+1)]
 for s in range(P):
  for f in FACES:bd([u[i+10*s] for i in f],[],len(f)-2)
 def w(i,j,t):return var((min(i,j),max(i,j),t),low,3)
 for i in range(K+1):
  for j in range(i):
   if can(i,j):bd([w(i,j,t)for t in range(2)],[u[i],u[j]],0)
 edges=[];out={}
 for i in range(K+1):
  for s in [0,1]:
   out[i,s]=[]
   for j in range(K+1):
    a=i if s else nxt[i];b=j if s else nxt[j]
    if not can(a,b):continue
    e=w(a,b,s)
    out[i,s].append((j,e))
    if i<K and j<K:
     edges.append((i+K*s,j+K*(1-s),((1-2*s)*shift[i])%24,e))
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
  if not res.success:print("failed",unit,res.message);return
  x=res.x; n0=len(rb)
  for seq in violations(2*K,24,4,E,x,unit*2.,20):bd([],seq,-2)
  for f in [0,1]:
   todo=[(0.,K,0,f,())]
   done=set()
   while todo:
    v,i,g,s,path=heapq.heappop(todo)
    if (i,g,s) in done:continue
    done.add((i,g,s))
    for j,e in out[i,s]:
     d=v+max(0,x[e])
     if j==K:
      good=(g==12 if s==f and mixed else s!=f and (g*(2*f-1))%24 in (9,21))
      if full:good=g!=0 or s!=f
      y=[u[K]];b=list(path)+[e]
      if s==f:(y if f==0 else b).append(adj)
      if good:y.append(z)
      goal=-1 if good else .95
      if sum(x[e] for e in y)>sum(x[e] for e in b)+goal*unit+1e-7:bd(y,b,goal)
     else:
      r=(g+(2*s-1)*shift[j])%24
      if (j,r,1-s) not in done:heapq.heappush(todo,(d,j,r,1-s,path+(e,)))
  if len(rb)==n0:break
 else:raise RuntimeError
 print("P unit mixed full steps excess",P,unit,mixed,full,it,round(x[z]/unit,8),"price",x[K],"adj",x[adj])
 if verbose or x[z]>=-1e-6:
  print('budget',x[:K+1])
  for i in range(K+1):print(i,' '.join(str(j)+':'+'/'.join('%.5g'%x[w(i,j,t)] for t in range(2)) for j in range(i)if can(i,j)))
 return x[z]/unit
if __name__=='__main__':
 for m,f in ((True,False),(False,False),(True,True)):
  z=short(mixed=m,full=f)
  if False:
   for n in (3,4,5,6,8,9,10,12):
    y=short(unit=n,mixed=m,full=f,low=1/n,integral=True)
    if y is not None and y>=-1e-7:break
