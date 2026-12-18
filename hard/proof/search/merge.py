from arc import *
class Merge(Arc):
 def __init__(self,p,r,doublecut=True,exclude2=True):
  w=Arc(p,r)
  assert len(w.F)==3
  # only first layer uncollapsed and dimer, positive orientation from first triangle.
  # vertex wedge records list of signed corners from original polygon
  s=w.F[0]; t=w.F[1]; u=w.F[2]; h=len(s)
  i=next(i for i in t if len(w.arc[i])>1)
  j=w.pre[i][0]
  # at common corner i of t right after double, wedge is (j,i). next corner is nx[i].
  # at pr[i] before double, wedge (pr[i],nx[j]); then next following negative u
  tiles=[[(k,) for k in s],[(j,i)]]
  a=w.nx[i]
  while a!=w.pr[i]:
   tiles[1].append((a,));a=w.nx[a]
  tiles[1].append((a,w.nx[j]))
  a=w.nx[w.nx[j]]
  while a!=j:
   tiles[1].append((a,));a=w.nx[a]
  self.tiles=tiles
  self.m=h;self.p=p
  # arcs = endpoints signed wedge data, plus list of suppressed original wedges after start before end
  def rev(x):return tuple(~a for a in reversed(x))
  def jump(x):
   return sum(w.v[i] for i in x)%p
  def reverse(q):
   src,mid,dst=q;return rev(dst),tuple(rev(x) for x in reversed(mid)),rev(src)
  def compatible(a,b):
   al,aw,ar=a;bl,bw,br=b
   if len(aw)!=len(bw):return False
   for x,y in zip(aw,reversed(bw)):
    if jump(x)+jump(y) not in (0,p):return False
    if exclude2 and len(x)==len(y)==1:return False
   return all(x[-1] in w.pre[y[0]] for x,y in zip((al,)+aw,(br,)+bw[::-1]))
  def offsets(tile,k,j):
   h=len(tile);l=(j-k)%h or h
   return (tile[k],tuple(tile[(k+z)%h] for z in range(1,l)),tile[j])
  allposs=[offsets(tile,i,j) for tile in tiles for i in range(len(tile)) for j in range(len(tile))]
  allposs+=list(map(reverse,allposs))
  poss=set(a for a in allposs if any(compatible(a,b) for b in allposs))
  self.C=[];self.F=[];self.arc={};self.pos={};self.nx={};self.pr={};self.f={};n=0
  for tile in tiles:
   h=len(tile)
   for k in range(h,max(0,h-1 if not doublecut else 0),-1):
    for ii in it.combinations(range(h),k):
     aa=[offsets(tile,i,j) for i,j in zip(ii[-1:]+ii[:-1],ii)]
     if not all(a in poss for a in aa):continue
     ff=tuple(range(n,n+k));n+=k;self.F.append(ff)
     for z,i in enumerate(ff):
      self.pos[i]=tile[ii[z]];self.pos[~i]=rev(self.pos[i]);self.arc[i]=aa[z];self.arc[~i]=reverse(aa[(z+1)%k])
      self.f[i]=self.f[~i]=ff
      self.C.extend((i,~i));self.nx[i]=j=ff[(z+1)%k];self.pr[j]=i;self.nx[~j]=~i;self.pr[~i]=~j
  self.n=n;self.v={i:jump(x) for i,x in self.pos.items()}
  self.pre={i:[j for j in self.C if compatible(self.arc[i],self.arc[self.nx[j]])] for i in self.C}
  self.post={i:[j for j in self.C if i in self.pre[j]] for i in self.C}
  self.T=T={};self.t=[]
  for i in range(n):
   for l,r in it.product(self.pre[i],self.post[i]):
    T[l,i,r]=T[~r,~i,~l]=len(self.t);self.t.append((l,i,r))
  self.d=len(self.t)
  self.nodes=nodes=[(l,i) for i in self.C for l in self.pre[i]]
  self.ix=ix={a:i for i,a in enumerate(nodes)}
  self.edges=[(ix[l,i],ix[i,r],self.v[i]%p,k) for (l,i,r),k in T.items()]
  self.minlen=3 if doublecut else 2
  self.cycs=[];self.fcs=[];self.hist=set()
if __name__=='__main__':
 for i in [51,21,12,66]:
  for cut in [False,True]:
   a=Merge(*Cs[i],doublecut=cut)
   print(i,cut,a.tiles,a.F,len(a.nodes),a.d)
   if cut:
    for f in a.F:print([a.arc[i] for i in f])
