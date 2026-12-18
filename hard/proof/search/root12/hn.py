from itertools import product,permutations
from rel5 import s,x,e
t = s**2
y = x/s**3
f=(0,1,-1,1,1,-1)
def prog(L):
 a=[i if j>0 else ~i for i,j in enumerate(f) for _ in range(abs(j))]
 c=set()
 for tup in product(range(6),repeat=(L-5)//2):
  if tuple(sorted(tup))!=tup: continue
  b=tuple(a+[v for k in tup for v in (k,~k)])
  first=min(b)
  for p in set(permutations(b[1:] if b[0]==first else b[:b.index(first)]+b[b.index(first)+1:])):
   z=(first,)+p
   if any(z[i]==~z[i-1] for i in range(L)):continue
   if any(z[i:]+z[:i]<z for i in range(1,L) if z[i]==first):continue
   c.add(z)
 return sorted(c)
def check(w,v):
 return evalw(w,v)==e
def makeY(v):
 Y=[t**i*v/t**i for i in range(6)]
 return Y+[~v for v in Y[::-1]]
def evalw(w,v):
 u=e
 for i in w:u=u*v[i]
 return u
if __name__=="__main__":
 print('t,x,y', t.order(),x.order(),y.order(), (t**3*y/t**3/y).order())
 for L in [5,7,9]:
  Y=makeY(y)
  c=prog(L)
  hits=[w for w in c if check(w,Y)]
  print(L,len(c),len(hits),hits[:6])
  open('hcand'+str(L)+'.g','w').write('cands:='+str([list(w) for w in c])+';;\n')
