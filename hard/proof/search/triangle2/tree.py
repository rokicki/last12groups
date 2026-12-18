from polygroup import *
from collections import Counter
from itertools import permutations
from functools import lru_cache
class Tree:
 def __init__(self,edges):
  self.E=edges
  ed=defaultdict(list)
  for i,j in edges:
   ed[i].append(j);ed[j].append(i)
  self.nodes=ed
  def path(i,j,skip=None):
   if i==j:return ()
   for u in ed[i]:
    if u==skip:continue
    g=path(u,j,i)
    if g!=None:return (u,)+g
  self.T={(i,j): tuple(30+k for k in path(i,j)[:-1]) for i,j in permutations(range(1,5),2)}
  self.Ta={tuple(sorted(k)):len(v) for k,v in self.T.items()}
 def expand(self,w):
  return sum(((i,)+self.T[gen(i),gen(j)] for i,j in zip(w,w[1:]+w[:1])),())
 def val(self,L):return sum(n*(self.Ta[k]+1) for k,n in L.items())
def tally(R):
 return Counter(tuple(sorted((gen(a),gen(b)))) for w in R for a,b in zip(w,w[1:]+w[:1]))
trees=[Tree([(k,j) for j in range(1,5) if j!=k]) for k in range(1,5)]
trees+=[Tree(list(zip(p,p[1:]))) for p in permutations(range(1,5)) if p[0]<p[-1]]
trees+=[Tree([(k,5) for k in range(1,5)])]
def cheap(D,budget=26):
 counts=Counter();records=defaultdict(list)
 for i,x in enumerate(D):
  L=tally(x)
  for j,t in enumerate(trees):
   s=t.val(L);counts[s]+=1
   if s>budget:continue
   z=tuple(t.expand(w) for w in x)
   f=flex(z)
   records[(s,f)].append((i,j))
 return counts,records
if __name__=='__main__':
 D=list(pickle.load(open('gauge.pkl','rb')))
 cnt,rec=cheap(D,int(sys.argv[1]))
 print('lengths',sorted(cnt.items())[:10],len(rec))
 for key in sorted(rec,key=lambda k:(-k[1][0],k[1][1]))[:12]:
  i,j=rec[key][0];x=D[i];L=[trees[j].expand(w) for w in x]
  print(key,len(rec[key]),i,j,outR(x),trees[j].E)
  if key[1][1]<200:print(Poly(L).desc())
