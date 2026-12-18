from columns import *
from heapq import heappop,heappush
def walks(q,w,D):
 nh,qmod=q.N,q.b.p
 adj=[[] for i in range(nh)]
 for i,j,r,k in q.verts.tolist():adj[i].append((j,r,w[k]))
 assert min(w[1:q.nv+1] if hasattr(q,'nv') else w[1:4991])>=0
 mm=2*D; bad=0; pops=0;best=None
 for s in range(nh):
  inf=mm+1;dist=[inf]*(3*nh*qmod)
  start=2*qmod*nh+s*qmod;d0=s*qmod
  h=[(0,start)];dist[start]=0
  while h:
   u,v=heappop(h)
   if u!=dist[v]:continue
   pops+=1
   e,r=divmod(v,qmod)
   k,i=divmod(e,nh)
   m=(k-1 if k>0 else 0)*nh
   for j,a,x in adj[i]:
    if j<s or u+x>mm:continue
    t=(m+j)*qmod+(r+a)%qmod
    if k==0 and t==d0:
     best=u+x if best is None else min(best,u+x)
     if u+x<mm:bad+=1
    if u+x<dist[t]:dist[t]=u+x; heappush(h,(u+x,t))
 print('walks',best,best/mm if best else None,'bad',bad,'pops',pops)
def verify(q,w,D):
 print('unit',D,'target',D*2)
 print('edge',max(w[x]+w[y]-w[i]-w[j] for x,y,i,j in q.pairs.tolist()))
 for M in q.F:
  costs=[sum(w[i] for i in l)-D*(len(l)-2) for l in M.tolist()]
  print('face',len(M),max(costs),'num bad',sum(c>0 for c in costs))
 walks(q,w,D)
def save(q,w,path):
 with open(path,'w') as f:
  for (kind,abcd),idx in sorted(q.tab.items()):
   print(kind,*abcd,w[idx],file=f)
if __name__=='__main__':
 q=LP(Arc(*Cs[21]),True)
 D,*w=map(int,open('cost21.txt'))
 save(q,w,'table21.txt')
 verify(q,w,D)
