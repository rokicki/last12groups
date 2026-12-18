from plane1 import *
from itertools import permutations, product
from collections import defaultdict
F2=[(0,1,1,1,1,-3),(1,2,2,2,2,-1),(2,0,0,0,0,-2)]
def plan(R,detail=False):
 L=defaultdict(list);swap=defaultdict(dict)
 for f,w in enumerate(R):
  for j,g in enumerate(w):
   l,r=(f,(j-1)%len(w)),(f,j)
   L[tuple(sorted((~g,w[(j+1)%len(w)])))].append(r)
   swap[g][l]=r;swap[~g][r]=l
 G=nx.Graph(list(L))
 planar,em=nx.check_planarity(G)
 if not planar:return None
 k=nx.node_connectivity(G)
 if detail:print('conn',k,'degrees',[len(swap[i]) for i in G])
 def cyc(z):
  i=z.index(min(z));return z[i:]+z[:i]
 orders=defaultdict(list)
 for i in G:
  N=list(em.neighbors_cw_order(i))
  for h in product(*(permutations(L[tuple(sorted((i,j)))])for j in N)):
   v=cyc(sum(h,()))
   orders[i].append((v,dict(zip(N,h))))
 V=[i for i in G if i>=0]
 choices=[]
 for i in V:
  opts=[]
  for s,d in orders[i]:
   for t,e in orders[~i]:
    q=cyc(tuple(swap[i][h]for h in s))
    if q==cyc(t[::-1]):opts.append((d,e,-1))
    elif q==t:opts.append((d,e,1))
  if detail:print(i,len(opts),Counter(z for _,_,z in opts))
  choices.append(opts)
  if detail:
   fmt=lambda d,u:tuple((j,[L[tuple(sorted((u,j)))].index(e) for e in k])for j,k in d.items()if len(k)>1)
   for d,e,s in opts:print('  ',s,fmt(d,i),fmt(e,~i))
 for mos in product(*choices):
  Z={i:d for i,(d,e,s) in zip(V,mos)}
  Z.update({~i:e for i,(d,e,s) in zip(V,mos)})
  if all(Z[i][j]==Z[j][i][::-1] for i,j in G.edges()):
   return [s for d,e,s in mos],Z
 return False
