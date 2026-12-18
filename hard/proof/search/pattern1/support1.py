from high import *
from fractions import Fraction
from collections import defaultdict
def extract(fn):
 d=pickle.load(open(fn+'.pkl','rb'))
 b=d['b'];pr,nx=b.pr,b.nx
 FF={};VS=defaultdict(list)
 W={tuple(k) for (typ,k),z in zip(d['data'],d['dual']) if abs(z)>1e-7 and typ=='F'}
 for f,M in zip(b.F,d['F']):
  for tup,row in zip(it.product(*[b.pre[i] for i in f]),M):
   if tuple(row) in W:FF[tuple(row)]=(f,tup)
 for k,v in (d['hmap'] if d['quad'] else b.T).items():
  VS[v if d['quad'] else v+1].append(k)
 def readV(row):
  def loop(seq):
   if len(seq)==len(row):
    if seq[-1][1:]==seq[0][:-1]:yield tuple(t[0] for t in seq)
    return
   for w in VS[row[len(seq)]]:
    if not seq or seq[-1][1:]==w[:-1]:yield from loop(seq+[w])
  return next(loop([]))
 F={};V={};multi={}
 for (typ,row),z in zip(d['data'],d['dual']):
  if abs(z)<1e-7:continue
  wt=Fraction(-z).limit_denominator(100000)
  if typ=='F':
   k=chr(65+len(F)//2)
   f,t=FF[row]
   F[k]=dict(zip(f,t))
   F[k.lower()]={~i:~nx[F[k][nx[i]]] for i in f}
  elif typ=='V':
   k=chr(65+len(V)//2)
   v=readV(row)
   V[k]=v; V[k.lower()]=tuple(~i for i in reversed(v))
  else:continue
  multi[typ,k]=wt
 return b,F,V,multi

def allowed(b,F,V):
 pr,nx=b.pr,b.nx
 sides={i:[] for i in b.C}
 for f,t in F.items():
  for i in t:sides[i].append(f)
 def opts(v,j):
  i=v[j]
  return [f for f in sides[i] if F[f][i]==v[j-1] and nx[F[f][nx[i]]]==v[(j+1)%len(v)]]
 cand={g:[opts(v,j) for j in range(len(v))] for g,v in V.items()}
 def poss():
  for g,v in V.items():
   for j,i in enumerate(v):
    for f in cand[g][j]:
     for h in cand[g][j-1]:
      yield (g,j),(f,i,h,v[j-1])
 def stable():
  pairmap=defaultdict(set)
  for (g,j),p in poss():pairmap[p].add((g,j))
  def op(f,i,h,l):return (h,nx[l],f,pr[i])
  ok={p for p in pairmap if op(*p) in pairmap}
  for g,v in V.items():
   for j,i in enumerate(v):
    a=cand[g][j]
    cand[g][j]=[f for f in a if any((f,i,h,v[j-1]) in ok for h in cand[g][j-1]) and any((h,v[(j+1)%len(v)],f,i) in ok for h in cand[g][(j+1)%len(v)])]
  return sum(len(t) for x in cand.values() for t in x)
 n=-1
 while (m:=stable())!=n:n=m
 return cand
if __name__=='__main__':
 b,F,V,m=extract(sys.argv[1]);c=allowed(b,F,V)
 for f in F:
  if f.isupper():print('f',f,m['F',f],F[f])
 for g,v in V.items():
  if g.isupper():print('v',g,m['V',g],v,[''.join(t) for t in c[g]])
