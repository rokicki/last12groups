from high import violations
import numpy as np
from scipy.optimize import linprog
from itertools import product
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check12 import ARCS,BUDGET,TABLE,FACES,compatible
def go(h,unit,fixed=0,low=0.,ext=1,k=4,c=0.):
 nxt={i:j for face in FACES for i,j in zip(face,face[1:]+face[:1])}
 nxt[10]=10
 shift=[1,1,-7,5,1,-7,5,1,-7,5,h]
 idx={}; rb=[]; rhs=[]; bounds=[]
 def var(x,m=-3*unit,M=3*unit):
  if x not in idx:idx[x]=len(idx);bounds.append((m,M))
  return idx[x]
 def bd(v,y,t):rb.append((v,y));rhs.append(t)
 def can(i,j):
  if i>j:i,j=j,i
  if j==10:return i<10 and len(ARCS[i])==1
  return compatible(ARCS[i],ARCS[j])
 u=[var(i) for i in range(11)]
 for f in FACES:bd([u[i] for i in f],[],unit*(len(f)-2))
 if fixed:
  for i in range(10):bounds[i]=(unit*BUDGET[i]/6,)*2
 def w(i,j,t):return var((min(i,j),max(i,j),t),low,3*unit)
 for i in range(11):
  for j in range(i):
   if can(i,j):
    bd([w(i,j,t) for t in range(2)],[u[i],u[j]],0)
    if fixed and i!=10:
     for t in range(2):bounds[w(i,j,t)]=(int(TABLE[i][j][t])*unit/6,)*2
 edges=[]
 for i,j in product(range(11),repeat=2):
  if can(i,j):edges.append((i,j+11,(-shift[i])%24,w(i,j,1)))
  if can(nxt[i],nxt[j]):edges.append((i+11,j,shift[i]%24,w(nxt[i],nxt[j],0)))
 E=np.asarray(edges,np.int32)
 a1=var('open1',0,unit); a0=var('open0',0,unit); cut=var('open',0,2*unit)
 # cost of each segment >= sum of endpoint costs
 # total open price >= cut
 bd([cut],[a1,a0],0)
 # optimization k * b-cut minimal, want k*(1-b)>=2-cut
 n=len(idx); obj=np.zeros(n);obj[u[10]]=k;obj[cut]=-1; bounds[u[10]]=(0.,unit-low*0.1)
 seen=set()
 for it in range(160):
  a=np.zeros((len(rb),n))
  for i,(y,z) in enumerate(rb):
   for j in y:a[i,j]+=1
   for j in z:a[i,j]-=1
  res=linprog(obj,a,rhs,bounds=bounds,integrality=1 if ext and unit>=2 else None,options={'time_limit':10})
  if not res.success:print('fail',h,unit,fixed,res.message);return
  x=res.x
  vs=set(tuple(sorted(seq)) for seq in violations(22,24,4,E,x,unit*2.,10))-seen
  for seq in vs:bd([],seq,-2*unit)
  seen.update(vs)
  for start in [1,0]:
   d={(10,start):(0,[])}
   for steps in range(15):
    new={}
    for (i,mode),(cost,path) in d.items():
     for j in range(11):
      b=i if mode else nxt[i];h2=j if mode else nxt[j]
      if not can(b,h2):continue
      e=w(b,h2,mode)
      g=cost+x[e];p=path+[e]
      if j==10:
       ends=[a1 if start else a0,a1 if mode else a0]
       if g+1.e-7<sum(x[e0] for e0 in ends):
        vs.add((start,mode,*p))
        bd(ends,p,0)
       continue
      key=(j,1-mode)
      new[key]=min(new.get(key,(1e6,[])),(g,p))
    d=new
  if not vs:break
 else:print('too many iter');return
 print(h,'D',unit,'fixed',fixed,'iters',it,'objective',res.fun/unit)
 print('b a0 a1',x[10],x[a0],x[a1], 'target at most',k-2);
 if res.fun <= (k-2)*unit+1.e-6 and x[10]<unit-1.e-6:
  print('budget',x[:11])
  if unit>=2 or fixed:
   for i in range(10 if fixed else 0,11):print(i,' '.join('/'.join('%.4g'%x[w(i,j,t)] for t in range(2)) if can(i,j) else '--' for j in range(11)))

if __name__=='__main__':
 for unit in [6,12,18]:go(13,unit,1,low=1,k=4)
