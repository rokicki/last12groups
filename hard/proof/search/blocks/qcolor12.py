from high import violations,_Highs,HighsStatus
from itertools import product
import numpy as np,scipy.sparse as sp
from check12 import ARCS,FACES,compatible
import heapq,time,pickle,sys

class Test:
 def __init__(self,price=0.5,mode=1):
  self.mode=mode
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
  def color(i,a):
   if i<=3 or i>=10:return -1
   if mode==0:return -1
   if mode==1:return int(a==10)
   if mode==2:return 0 if a<=3 else 1 if a<=6 else 2 if a<=9 else 3
   if mode==3:return a
   if mode==4:return int(a<=3)
   if mode==5:return int(a in (6,9))
   raise ValueError
  def z(t,i,j,a,b,u,v):
   if i>j:i,j,a,b,u,v=j,i,b,a,v,u
   return var(('z',t,i,j,a,b,u,v))
  def y(i,j,a,l):return var(('y',i,j,a,l),-2)
  obj=var('target',0,1.1)
  adj=var('adj',-0.95+price,.95-price)
  E=[];B=[]
  for i in range(10):
   for j in mate[i]:
    if i>=j:continue
    if j==10:
     for a,l in product(mate[pr[i]],mate[nx[i]]):
      B.append((z(0,i,10,a,10,color(nx[i],l),-1),z(1,i,10,l,10,color(pr[i],a),-1),y(i,10,a,l)))
    else:
     for a,b,l,r in product(mate[pr[i]],mate[pr[j]],mate[nx[i]],mate[nx[j]]):
      E.append((z(0,i,j,a,b,color(nx[i],l),color(nx[j],r)),z(1,i,j,l,r,color(pr[i],a),color(pr[j],b)),y(i,j,a,l),y(j,i,b,r)))
  self.E=np.array(E,np.int32)
  self.B=np.array(B,np.int32)
  self.F=[[y(i,ns[j],ns[j-1],ns[(j+1)%len(f)]) for j,i in enumerate(f)] for f in FACES for ns in product(*(mate[i]for i in f))]
  nodes=[(i,a,b,u,s) for i in range(10) for a,b,u,s in product(mate[i],mate[nx[i]],sorted({color(pr[i],w) for w in mate[pr[i]]}),[0,1])]
  self.nodes=nodes
  closed=[];out=[[]for t in nodes];opening=[[],[]];final={}
  for k,(i,a,b,u,s) in enumerate(nodes):
   if a==10 and b==10:continue
   prev=b if s else a
   opp=a if s else b
   z0=i if s else nx[i]
   if prev==10:
    v=z(1-s,10,nx[i] if s else i,10,opp,-1,u)
    opening[1-s].append((k,((1-2*s)*delta[i])%24,v))
   if opp==10:
    final[k]=z(s,z0,10,prev,10,u,-1);continue
   for t,(j,d,e,w,r) in enumerate(nodes):
    if s==r or (j if s else nx[j])!=opp or (d if s else e)!=z0:continue
    v=z(s,z0,opp,prev,e if s else d,u,w)
    move=((2*s-1)*delta[j])%24
    out[k].append((t,move,v))
    if prev!=10 and (e if s else d)!=10:closed.append((k,t,move,v))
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
    pickle.dump({k:v for k,v in vars(self).items() if k!='h'},open('qc12_'+str(self.mode)+'_'+str(self.price)+'.pkl','wb'))
    return
if __name__=='__main__':Test(mode=int(sys.argv[1])).solve()
