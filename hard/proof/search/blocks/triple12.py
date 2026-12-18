from high import violations
import numpy as np, scipy.sparse as sp
from itertools import product
from scipy.optimize import linprog
from check12 import ARCS,FACES,compatible
import sys,heapq,pickle
def test(h=13,m=3,lo=0.,save=True):
 assert h%24 not in (1,5,17)
 nx={i:j for f in FACES for i,j in zip(f,f[1:]+f[:1])}
 nx[10]=10
 pr={j:i for i,j in nx.items()}
 delta=[1,1,-7,5,1,-7,5,1,-7,5,h]
 def ok(i,j):
  if i>j:i,j=j,i
  if j==10:return i!=10 and len(ARCS[i])==1
  return compatible(ARCS[i],ARCS[j])
 mate={i:[j for j in nx if ok(i,j)]for i in nx}
 rows=[];seen=set();idx={};bounds=[]
 def var(t,l=lo,u=2.):
  if t not in idx:idx[t]=len(idx);bounds.append((l,u))
  return idx[t]
 def add(x,y,b=0):
  key=(tuple(sorted(x)),tuple(sorted(y)),b)
  if key not in seen:rows.append(key);seen.add(key)
 def y(i,l,r):return var((i,l,r))
 def d(s,l):return var(('d',s,l),-2.,2.)
 obj=var('target',-5,10)
 for f in FACES:
  for ns in product(*(mate[i]for i in f)):
   add([y(i,ns[j-1],ns[j]) for j,i in enumerate(f[1:]+f[:1])],[],len(f)-2) if False else add([y(i,ns[j],ns[(j+1)%len(f)]) for j,i in enumerate(f)],[],len(f)-2)
 for l in range(1,m+1):
  for ns in product(mate[10],repeat=l):
   cost=[y(10,i,j) for i,j in zip(ns,ns[1:])]
   minus=[d(0,ns[0]),d(1,ns[-1])]
   if l==m:add(cost,minus+[obj])
   else:add(cost,minus,l-0.05)
 # state (a,i,s) just crossed from a to i at a terminal (s=1) or initial (0)
 def cross(i,s):return i if s else nx[i]
 nodes=[(a,i,s)for a,i,s in product(nx,nx,[0,1]) if ok(cross(a,s),cross(i,s))]
 nid={v:i for i,v in enumerate(nodes)}
 E=[];out={t:[] for t in nodes}
 for a,i,s in nodes:
  for j in nx:
   if (i,j,1-s) not in nid:continue
   v=y(i,a,nx[j]) if s else y(i,j,nx[a])
   out[a,i,s].append(((i,j,1-s),v))
   E.append((nid[a,i,s],nid[i,j,1-s],((2*s-1)*delta[i])%24,v))
 E=np.array(E,np.int32)
 dim=len(idx)
 for it in range(120):
  row=[];col=[];data=[]
  for j,(xx,yy,t) in enumerate(rows):
   for z in xx:row.append(j);col.append(z);data.append(1.)
   for z in yy:row.append(j);col.append(z);data.append(-1.)
  A=sp.coo_matrix((data,(row,col)),shape=(len(rows),dim)).tocsr()
  sol=linprog([1.]+[0.]*(dim-1),A,[t[-1]for t in rows],bounds=bounds)
  if not sol.success:print("fail",h,m,sol.message);return
  x=sol.x;n0=len(rows)
  for seq in violations(len(nodes),24,4,E,x,2.,12):add([],seq,-2.)
  for u in nodes:
   if u[0]!=10:continue
   a=d(u[2],cross(u[1],u[2]))
   pq=[(0.,u,())];done=set()
   while pq:
    w,z,p=heapq.heappop(pq)
    if z in done:continue
    done.add(z)
    i,j,s=z
    if j==10:
     b=d(s,cross(i,s))
     if x[a]+x[b]>w+1e-7:add([a,b],p)
    for v,l in out[z]:
     if v not in done:heapq.heappush(pq,(w+max(0,x[l]),v,p+(l,)))
  if len(rows)==n0:break
 else:raise RuntimeError()
 print(h,m,len(idx),len(rows),it,'goal',m-2,'cost',x[0], 'extra',m-2-x[0])
 if save:pickle.dump((idx,bounds,rows,sol),open("tr%d_%d.pkl"%(h,m),"wb"))
 return x[0]
if __name__=='__main__':
 for h in [13,9,21]:
  for m in [2,3,4]:test(h,m)
