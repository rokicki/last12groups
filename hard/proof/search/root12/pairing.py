from multiface import *
def neighbors(m):
 def reverse(a):return ~a if False else ~a
 def pairs(a,b):
  def normpair(a,b):
   return min((a,b),(b,a),(tuple(~i for i in a[::-1]),tuple(~i for i in b[::-1])),(tuple(~i for i in b[::-1]),tuple(~i for i in a[::-1])))
  flip=lambda a:tuple(~i for i in a[::-1])
  v=flip(b)
  u=lambda x: x if x>=0 else ~x
  def comp(w):
   f=m.faces[m.ix[u(w[0])]]
   if w[0]<0:f=flip(f)
   j=f.index(w[0]);return (f[j:]+f[:j])[len(w):]
  c,d=comp(a),comp(b)
  if m.compat(c[:1],d[-1:]) or m.compat(c[-1:],d[:1]):return
  def ori(i):return m.raw[i] if i>=0 else ~m.raw[~i]
  i,j=ori(a[0]),ori(v[0])
  k=i-j if i>=0 else j-i
  w=tuple(ori(x) for x in c)+shw(tuple(ori(x) for x in d),k)
  assert len(reduce(w))==len(w)
  yield normalize(w),normpair(a,b)
 G=defaultdict(set)
 for z in m.allruns:
  for v in m.options(z):
   for a,b in pairs(z,v):G[a].add(b)
 return G
if __name__=='__main__':
 for i,j in bases:
  m=Multi([A[i],A[j]])
  cand=neighbors(m)
  doubles={w:v for w,v in cand.items() if len(v)>1 or w in [A[i],A[j]]}
  print(i,j,'neq',sum(len(v) for v in doubles.values()),'in',len(doubles))
  if i==1 or j==6:
   for w,ls in doubles.items():print(' ',w,ls)
