"""Restrict the curvature test to a subset of compressed shapes."""
from high import *

def restrict(b,fids):
 b.F=[b.F[i] for i in fids]
 idx=[i for f in b.F for i in f]
 b.C=[k for i in idx for k in (i,~i)]
 b.pre={i:[j for j in b.pre[i] if j in b.C] for i in b.C}
 b.post={i:[j for j in b.post[i] if j in b.C] for i in b.C}
 b.T=T={};b.t=[]
 for i in idx:
  for l,r in it.product(b.pre[i],b.post[i]):
   T[l,i,r]=T[~r,~i,~l]=len(b.t);b.t.append((l,i,r))
 b.d=len(b.t)
 b.nodes=nodes=[(l,i) for i in b.C for l in b.pre[i]]
 b.ix=ix={a:i for i,a in enumerate(nodes)}
 b.edges=[(ix[l,i],ix[i,r],b.v[i]%b.p,k) for (l,i,r),k in T.items()]
 return b
if __name__=='__main__':
 for title in sys.argv[1:]:
  ids=list(map(int,title[1:]))
  b=restrict(Arc(6,'bbbaBBaa'),ids)
  q=LP(b,quad=title[0].lower()=='q')
  q.solve(title,title[0].isupper())
