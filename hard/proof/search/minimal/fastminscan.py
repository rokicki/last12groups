from minrel import *
from minstar import *
from mincore import *
def sig(tag,cost):
 b=build(tag,cost)
 q=Minimal(b.p,b)
 X=Stars(b)
 n3=sum(1 for t in X.cycle(3))
 return n3,tuple(sorted(map(lambda f:len(f[0]),q.F))),q.m,tuple(sorted(q.P.items()))
if __name__=='__main__':
 for tag in sys.argv[1:]:
  u=build(tag);d={}
  for cost in sorted(product(range(1,6),repeat=len(u.words)),key=sum):
   # a cost need not be allowed if entire cell can be replaced more cheaply
   b=build(tag,cost)
   if any(b.lib[canonical(w)]<c for w,c in zip(b.words,cost)):continue
   v=sig(tag,cost)
   key=str(v[-1])
   if key not in d:d[key]=(*v[:-1],cost)
  print(tag,len(d),flush=True)
  for t in sorted(d.values(),key=lambda t:(sum(1. for j in t[1]if j<4),t[0],len(t[1]),t[2]))[:17]:print(*t,flush=True)
