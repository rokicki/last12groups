import networkx as nx
from multi1 import *
from collections import Counter
r=(0,0,0,-2,-3,1,-3)
A=[tuple((i+j)%3 if i>=0 else ~((~i+j)%3) for i in r) for j in range(3)]
B=[shift(ORIG,j)for j in range(6)]
if __name__=='__main__':
 for d,Q in enumerate([A,B,R,drop2(1,0,0),drop2(3,0,0),[(0,1,1,1,1,-3),(1,2,2,2,2,-1),(2,0,0,0,0,-2)]]):
  C=Counter(tuple(sorted((~i,j)))for w in Q for i,j in zip(w,w[1:]+w[:1]))
  g=nx.Graph(list(C))
  print(d,len(C),nx.check_planarity(g)[0],sorted(C.values()),C if d==0 else '')
