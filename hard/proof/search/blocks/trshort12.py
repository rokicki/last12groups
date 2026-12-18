from high import violations
import numpy as np, scipy.sparse as sp
from itertools import product
from scipy.optimize import linprog
from check12 import ARCS,FACES,compatible
import sys,heapq,pickle,time

def test(lo=0.,scale=1,integer=False,mode=0):
 nstart=time.time()
 nx={i:j for f in FACES for i,j in zip(f,f[1:]+f[:1])}
 nx[10]=10
 pr={j:i for i,j in nx.items()}
 delta=[1,1,-7,5,1,-7,5,1,-7,5,0]
 def ok(i,j):
  if i>j:i,j=j,i
  if j==10:return i!=10 and len(ARCS[i])==1
  return compatible(ARCS[i],ARCS[j])
 mate={i:[j for j in nx if ok(i,j)]for i in nx}
 rows=[];seen=set();idx={};bounds=[]
 def var(t,l=lo,u=2.):
  if t not in idx:idx[t]=len(idx);bounds.append((l*scale,u*scale))
  return idx[t]
 def add(x,y,b=0):
  key=(tuple(sorted(x)),tuple(sorted(y)),b)
  if key not in seen:rows.append(key);seen.add(key)
 def y(i,l,r):return var((i,l,r))
 obj=var('target',0,1.3)
 adj=var('adj',-.95,.95)
 for f in FACES:
  for ns in product(*(mate[i]for i in f)):
   add([y(i,ns[j],ns[(j+1)%len(f)]) for j,i in enumerate(f)],[],len(f)-2)
 def cross(i,s):return i if s else nx[i]
 nodes=[(a,i,s)for a,i,s in product(nx,nx,[0,1]) if ok(cross(a,s),cross(i,s))]
 nid={v:i for i,v in enumerate(nodes)}
 E=[];out={t:[] for t in nodes}
 for a,i,s in nodes:
  if i==10:continue
  for j in nx:
   if (i,j,1-s) not in nid:continue
   v=y(i,a,nx[j]) if s else y(i,j,nx[a])
   out[a,i,s].append(((i,j,1-s),v))
   if a!=10 and j!=10:E.append((nid[a,i,s],nid[i,j,1-s],((2*s-1)*delta[i])%24,v))
 E=np.array(E,np.int32)
 dim=len(idx)
 for it in range(120):
  row=[];col=[];data=[]
  for j,(xx,yy,t) in enumerate(rows):
   for z in xx:row.append(j);col.append(z);data.append(1.)
   for z in yy:row.append(j);col.append(z);data.append(-1.)
  A=sp.coo_matrix((data,(row,col)),shape=(len(rows),dim)).tocsr()
  sol=linprog([-1.]+[0.]*(dim-1),A,[t[-1]*scale for t in rows],bounds=bounds,integrality=(1 if integer else None),options={'time_limit':30.})
  if not sol.success:print("fail",sol.message);return
  x=sol.x;n0=len(rows)
  for seq in violations(len(nodes),24,4,E,x,2.*scale,5):add([],seq,-2.)
  for a in (0,1):
   pq=[(0.,0,t,()) for t in nodes if t[0]==10 and t[-1]==a];heapq.heapify(pq)
   done=set()
   while pq:
    w,g,z,p=heapq.heappop(pq)
    if (z,g) in done:continue
    done.add((z,g));i,j,s=z
    if j==10:
     good=(g==12 if s==a else g*(2*a-1)%24 in (9,21))
     if good:
      pos=[obj];neg=list(p)
      if s==a:(pos if a==0 else neg).append(adj)
      if sum(x[z0]for z0 in pos)>sum(x[z0] for z0 in neg)+1e-7:add(pos,neg)
     continue
    r=(g+(2*s-1)*delta[j])%24
    for v,l in out[z]:
     if (v,r) not in done:heapq.heappush(pq,(w+max(0,x[l]),r,v,p+(l,)))
  if it%5==0:print(it,round(time.time()-nstart,1),x[0]/scale,len(rows))
  if n0==len(rows):break
 else:raise RuntimeError()
 print("DONE",len(idx),len(rows),it,'cost',x[0]/scale,'adjustment',x[1]/scale)
 pickle.dump((idx,bounds,rows,sol),open("ts12_"+str(scale)+".pkl","wb"))
 return x[0]/scale

if __name__=='__main__':
 test()
