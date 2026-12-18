import pickle,sys
from fractions import Fraction
from collections import Counter
import itertools as it
def sh(fn):
 d=pickle.load(open(fn+'.pkl','rb'))
 b=d['b'];print(fn,b.F,'vals',[(i,b.arc[i],b.v[i]) for i in range(b.n)])
 vmap={k:v[0] for k,v in enumerate(d['verts'])}
 invs={v:k for k,v in d['hmap'].items()} if d['quad'] else {}
 FF={}
 for f,M in zip(b.F,d['F']):
  for tup,row in zip(it.product(*[b.pre[i] for i in f]),M):
   FF[tuple(row)]=(f,tup)
 for (typ,k),v in zip(d['data'],d['dual']):
  if abs(v)<1.e-7:continue
  g=Fraction(-v).limit_denominator(100000)
  if typ=='F':print(typ,g,FF[k])
  if typ=='V':
   Vwords=[]
   def match(l,u):
    if len(l)==len(k):
     if all(l[h][1:]==l[(h+1)%len(k)][:-1] for h in range(len(k))):
      Vwords.append(tuple(a[0] for a in l))
     return
    for a in (d['hmap'] if d['quad'] else b.T):
     if (d['hmap'][a] if d['quad'] else b.T[a]+1)==k[len(l)] and (not l or a[:-1]==l[-1][1:]):match(l+[a],u)
   match([],[])
   print(typ,g,Vwords[0])
if __name__=='__main__':sh(sys.argv[1])
