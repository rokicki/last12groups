from trelim import *
from collections import defaultdict
def hnf(L):
 H=defaultdict(list)
 for p in L:
  if p:H[pivot(p)].append(p)
 B={}
 while H:
  m=max(H,key=order);rows=H.pop(m)
  piv=min(rows,key=lambda p:(abs(p[m]),norm(p)))
  if piv[m]<0:piv=neg(piv)
  t=piv[m]
  for p in rows:
   p=diff(p,piv,(p[m]+t//2)//t)
   if p:H[pivot(p)].append(p)
  if m in H:
   H[m].append(piv)
  else:B[m]=piv
 def tidy(p):
  for j,r in B.items():
   if j in p:
    p=diff(p,r,(p[j]+r[j]//2)//r[j])
  return p
 for m in reversed(B):
  r=B[m]
  B[m]=dict(tidy({i:c for i,c in r.items() if i!=m}))
  B[m][m]=r[m]
 return B,tidy
def test(W,k,h,top,fr=False):
 L=setup(W,k,h,fr)
 for i in range(5):
  B,tidy=hnf(L)
  V=[tidy(v)for v in goals()]
  print('step',i,'vars',len(B),'coef',max(vv.bit_length() for v in B.values()for vv in v.values()),'defects',list(map(norm,V)),flush=True)
  if not any(V[1:]):return True
  L=list(B.values())
  for j in sorted(B,key=order):
   if order(j)[0]<top:
    for x0 in units[1:]:L.append(times(B[j],x0))
if __name__=='__main__':
 for n in sys.argv[1:]:
  W=gets3(n)
  for k in signlist(W):
   print(n,k,flush=True);test(W,k,1,4)
