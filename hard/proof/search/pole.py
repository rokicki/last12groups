from sphere import *
from collections import defaultdict
g=defaultdict(list)
links={}
for fi,ls in K.items():
 z,h=ls[0];i=fi[1]
 links[fi]=(z,sum(w.v[u] for u in V[z][:h]))
for (f,i),(v,t) in links.items():
 u,s=links[f,pr[i]];s+=w.v[pr[i]]
 def word(k):
  return 'a'*(k%6) if k%6<=3 else 'A'*(6-k%6)
 r=word(s)+('b' if w.w.b[w.arc[i][0]]==1 else 'B')*len(w.arc[i])+word(-t)
 g[u].append((v,r,(f,i)))
for v,l in g.items():print(v,l)
def dfs(used,v,letters,edges):
 if v=='u':
  print(' '.join(used+[v]),letters,edges);return
 for b,m,i in g[v]:
  if b in used or len(used)>5:continue
  if False and letters[-1]==m[0].swapcase():continue
  dfs(used+[v],b,letters+m,edges+[i])
dfs([],'U','',[])
