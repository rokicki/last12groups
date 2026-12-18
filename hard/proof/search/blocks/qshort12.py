from high import violations,_Highs,HighsStatus
from itertools import product
import numpy as np,scipy.sparse as sp
from check12 import ARCS,FACES,compatible
import heapq,time,pickle,sys

class Test:
 def __init__(self,price=0.5):
  self.start=time.time()
  self.price=price
  nx={i:j for f in FACES for i,j in zip(f,f[1:]+f[:1])}
  nx[10]=10
  pr={j:i for i,j in nx.items()}
  delta=[1,1,-7,5,1,-7,5,1,-7,5,0]
  def ok(i,j):
   if i>j:i,j=j,i
   if j==10:return i!=10 and len(ARCS[i])==1
   return compatible(ARCS[i],ARCS[j])
  mate={i:[j for j in nx if ok(i,j)]for i in nx}
  self.saw=set();self.constraints=[];idx=self.idx={};self.bounds=[]
  def var(t,l=0.,u=2.):
   if t not in idx:idx[t]=len(idx);self.bounds.append((l,u))
   return idx[t]
  def z(t,i,j,a,b):
   if i>j:i,j,a,b=j,i,b,a
   return var(('z',t,i,j,a,b))
  def y(i,j,a,l):return var(('y',i,j,a,l),-2)
  obj=var('target',0,1.1)
  adj=var('adj',-0.95+price,.95-price)
  E=[];B=[]
  for i in range(10):
   for j in mate[i]:
    if i>=j:continue
    if j==10:
     for a,l in product(mate[pr[i]],mate[nx[i]]):
      B.append((z(0,i,10,a,10),z(1,i,10,l,10),y(i,10,a,l)))
    else:
     for a,b,l,r in product(mate[pr[i]],mate[pr[j]],mate[nx[i]],mate[nx[j]]):
      E.append((z(0,i,j,a,b),z(1,i,j,l,r),y(i,j,a,l),y(j,i,b,r)))
  self.E=np.array(E,np.int32)
  self.B=np.array(B,np.int32)
  self.F=[[y(i,ns[j],ns[j-1],ns[(j+1)%len(f)]) for j,i in enumerate(f)] for f in FACES for ns in product(*(mate[i]for i in f))]
  def cross(i,s):return i if s else nx[i]
  nodes=[(a,l,i,s) for s in (0,1) for l in nx for a,i in product(nx,nx) if ok(cross(a,1-s),cross(l,1-s)) and ok(cross(l,s),cross(i,s))]
  nid={v:i for i,v in enumerate(nodes)}
  self.nodes=nodes
  closed=[];out=[[]for t in nodes];opening=[[],[]];final={}
  for k,(a,l,i,s) in enumerate(nodes):
   if l==10:continue
   if i==10:
    final[k]=z(s,cross(l,s),10,cross(a,1-s),10);continue
   turn=((2*s-1)*delta[i])%24
   for b in nx:
    if (l,i,b,1-s) not in nid:continue
    t=nid[l,i,b,1-s];v=z(s,cross(l,s),cross(i,s),cross(a,1-s),cross(b,1-s))
    out[k].append((t,turn,v))
    if a!=10 and b!=10:closed.append((k,t,turn,v))
  for s,i,b in product([0,1],range(10),range(10)):
   if (10,i,b,1-s) not in nid:continue
   u=nid[10,i,b,1-s]
   v=z(s,10,cross(i,s),10,cross(b,1-s))
   opening[s].append((u,((2*s-1)*delta[i])%24,v))
  self.closed=np.array(closed,np.int32)
  self.opening,self.final,self.out=opening,final,out
  self.n=len(idx)
  h=self.h=_Highs()
  for k,v in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex'),('simplex_strategy',1)]:h.setOptionValue(k,v)
  n=self.n
  assert h.addCols(n,np.r_[-1.,np.zeros(n-1)],np.array([l for l,u in self.bounds]),np.array([u for l,u in self.bounds]),0,np.zeros(n,dtype=np.int32),np.zeros(0,dtype=np.int32),np.zeros(0))==HighsStatus.kOk
  print("n",n,"E B F",len(E),len(B),len(self.F),"closed",len(closed),"N",len(nodes))
  self.add([(f,[],len(f)-2)for f in self.F]+[(e[:2],e[2:],price) for e in B])
 def add(self,rows):
  ll=[];r=[];c=[];d=[]
  for p,m,b in rows:
   key=(tuple(sorted(p)),tuple(sorted(m)),b)
   if key in self.saw:continue
   self.saw.add(key);self.constraints.append(key)
   i=len(ll);ll.append(b)
   for j in p:r.append(i);c.append(j);d.append(1.)
   for j in m:r.append(i);c.append(j);d.append(-1.)
  if not ll:return 0
  n=len(ll)
  X=sp.coo_matrix((d,(r,c)),shape=(n,self.n)).tocsr()
  assert self.h.addRows(n,np.full(n,-1e30),np.array(ll,dtype=float),X.nnz,X.indptr,X.indices,X.data)==HighsStatus.kOk
  return n
 def exterior(self,x):
  for a in [0,1]:
   todo=[(max(0.,x[e]),u,g,(e,))for u,g,e in self.opening[a]]
   heapq.heapify(todo);done=set()
   while todo:
    d,u,g,path=heapq.heappop(todo)
    if (u,g) in done:continue
    done.add((u,g))
    if u in self.final:
     b=self.nodes[u][-1]
     if (g==12 if a==b else (g*(2*a-1))%24 in (9,21)):
      v=self.final[u]
      y=[0];k=list(path)+[v]
      if a==b:(y if a==0 else k).append(1)
      if sum(x[e]for e in y)+self.price>sum(x[e]for e in k)+1e-7:yield y,k,-self.price
     continue
    for t,r,e in self.out[u]:
     h=(g+r)%24
     if (t,h) not in done:heapq.heappush(todo,(d+max(0.,x[e]),t,h,path+(e,)))
 def step(self):
  h=self.h;h.run()
  assert h.modelStatusToString(h.getModelStatus())=='Optimal'
  self.x=x=np.array(h.getSolution().col_value)
  Y=x[self.E]
  excess=Y[:,0]+Y[:,1]-Y[:,2]-Y[:,3]
  bad=np.where(excess>1.e-7)[0]
  if len(bad)>1200:bad=bad[np.argpartition(excess[bad],-1200)[-1200:]]
  a=self.add([(e[:2],e[2:],0.) for e in self.E[bad]])
  b=self.add([([],s,-2.)for s in violations(len(self.nodes),24,4,self.closed,x,2.,2)])
  c=self.add(list(self.exterior(x)))
  print(round(time.time()-self.start,2),len(self.constraints),round(x[0],8),round(x[1],8),'add',a,b,c,flush=True)
  return a+b+c
 def solve(self):
  for i in range(250):
   if not self.step():
    self.dual=np.array(self.h.getSolution().row_dual)
    pickle.dump({k:v for k,v in vars(self).items() if k!='h'},open('qs12_'+str(self.price)+'.pkl','wb'))
    return
if __name__=='__main__':Test(*(float(a) for a in sys.argv[1:])).solve()
