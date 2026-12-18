"""Arc endpoint charges with additional face-corner corrections."""
from euopt2 import *
class Context(BaseLP):
 def __init__(self,s,m):
  self.setup(s);self.m=m
  slot=s.slot;h=s.h;M=groups(m);ix=({},{});mat=[set(),set()]
  point=self.point={};bud=self.bud={}
  def theta(i,k,t):
   return self.var(('t',min((slot[i],k,t),(~slot[i],t,k))))
  for l,i,k,e in s.end:
   point[l,i,k,e]=self.var(('p',min((slot[l],slot[i]),(~slot[i],~slot[l])),k,e))
   j=i
   if j<0:
    for a in range(k):j=s.pr[j]
    j=~j
   bud[i,k]=self.var(('b',slot[j],k))
  F=defaultdict(set)
  for family in s.faces:
   for g,L in family:
    t=[]
    for j,i in enumerate(g):
     a,b=L[j],L[(j+1)%len(L)]
     t.extend([(bud[i,a],1),(theta(i,a,b),1)])
     F[slot[i]].add((a,b))
     F[~slot[i]].add((b,a))
    self.abc.append((len(g)-2,t))
  for z,q in s.end.items():
   if z<q:
    k=z[2]
    self.abc.append((0,[(point[z],1),(point[q],1),(bud[z[1],k],-1),(bud[q[1],k],-1)]))
  # State at i carries incoming length k. A transition to j of length b
  # has cost theta(i,k,b) + edge cost (i,j,b,e).
  ids={};self.table=[[0,0]]
  co=set()
  for i,j,b,e in s.end:
   a=slot[i];c=slot[j];tp=int(isinstance(h[i],int))
   nm=ix[tp]
   for k,t in F[a]:
    if t!=b:continue
    if not any(l==b for l,dummy in F[c]):continue
    x=(a,k);y=(c,b)
    for v in (x,y):
     if v not in nm:nm[v]=len(nm)
    pair=(theta(i,k,b),point[i,j,b,e])
    if pair not in ids:
     ids[pair]=len(self.table);self.table.append(pair)
     self.abc.append((0,[(p,-1)for p in pair]))
    mat[tp].add((nm[x],nm[y],jumpid(h[i],e,m),ids[pair]))
  self.graphs=[(len(o),v,np.array(sorted(Y),np.int32))for o,v,Y in zip(ix,M,mat)]
  self.table=np.array(self.table)
  self.initLP([-5]*len(self.vars),[5]*len(self.vars))
 def cuts(self,x,cap):
  wt=x[self.table].sum(axis=1)
  assert min(wt)>-2.e-6
  for n,M,E in self.graphs:
   for t in violations(n,M,E,wt,cap,3):
    yield tuple(j for k in t for j in self.table[k])
if __name__=='__main__':
 m=int(sys.argv[1]);poss=possibilities()
 for i in map(int,sys.argv[2:]):
  s=Diag([(1,u)*3]+([] if i<0 else [poss[i]]))
  h=Context(s,m);h.solve('euct'+str(i)+'m'+str(m),limit=140)
