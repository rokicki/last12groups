# native edge indices only, no arc classes required
from itertools import product
from heapq import heappop,heappush
def check(w,unit,debug=True):
 faces=((0,1,2,3),(0,2,3),(1,2,3))
 tip=[0,1,2,3,0,2,3,1,2,3]
 offset=[0,1,2,-5]
 vertices=range(len(tip))
 above=[tip.index(i) for i in range(4)]
 prv=[3,0,1,2, 6,4,5, 9,7,8]
 nxt=[prv.index(i) for i in vertices]
 inside=[(tip[i]-tip[prv[i]])%4 for i in vertices]
 def edge(i):
  return tuple((tip[i]-j)%4 for j in reversed(range(inside[i])))
 def valid(i,j):
  if tip[i]==tip[j] or inside[i]!=inside[j]:return False
  return len({(offset[u]-offset[v])%24 for u,v in zip(edge(i),edge(j))})==1
 adjacent=[[j for j in vertices if valid(i,j)] for i in vertices]
 costs={(~l,i,~r):int(x) for (l,i,r),x in w.items()}
 # stores (neighbor along incoming, corner, neighbor along outgoing). use neighbor corner indices, not edges
 for f in [(0,1,2,3),(4,5,6),(7,8,9)]:
  M=0; number=0
  for across in product(*(adjacent[i] for i in f)):
   mapping=dict(zip(f,across));number+=1
   angle=sum(costs[mapping[i],i,prv[mapping[nxt[i]]]] for i in f)
   M=max(M,angle)
   assert angle<=(len(f)-2)*unit,(f,mapping,angle)
  if debug:print(f,'max',M,'cases',number)
 # vertex, alternate positive (+) and negative (-)
 # state (j,i), last negative at corner j, current positive at corner i.
 # clockwise around vertex from incoming to outgoing:
 # negative j (j incoming pos) glued to positive i (i incoming pos)
 # positive i (nxt i) to negative k (nxt k)
 # negative k (k) to positive l (l)
 shift=[(offset[tip[i]]-offset[(tip[i]+1)%4])%24 for i in vertices]
 # jumps between actual indices of incoming and outgoing c edges
 adj={}
 for i in vertices:
  for j in adjacent[i]:
   adj[j,i]=[]
   for f in adjacent[nxt[i]]:
    k=prv[f]
    for l in adjacent[k]:
     angle=costs[j,i,k]+costs[l,k,i]
     adj[j,i].append(((k,l),(shift[i]-shift[k])%24,angle))
 # at least 2 steps of this graph, return same residue
 best=10**9
 for start in adj:
  dist={};q=[(0,start,0,0)]
  while q:
   cost,state,resid,depth=heappop(q)
   if (state,resid,depth) in dist:continue
   dist[state,resid,depth]=cost
   if depth==2 and state==start and resid==0:best=min(best,cost);break
   for nn,jump,angle in adj[state]:
    new=(nn,(resid+jump)%24,min(2,depth+1))
    if new not in dist:heappush(q,(cost+angle,)+new)
 if debug:print('vertex min',best,'needed',2*unit,'num states',len(adj))
 assert best>=2*unit
if __name__=='__main__':
 from arc import Arc,Cs
 a=Arc(*Cs[12]);print(a.solve())
 import json
 wt=dict(zip(a.t,map(int,(a.res.x[:-1]*36).round())))
 check(wt,36)
 json.dump([list(k)+[v] for k,v in wt.items()],open('weight12a.json','w'))
