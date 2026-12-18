from trace3 import *
def order(m):return (sum(unpack(m)),m)
from functools import lru_cache
order=lru_cache(None)(order)
def norm(f):return sum(v.bit_length()for v in f.values())
def pivot(f):return max(f,key=order)
def neg(f):return {i:-v for i,v in f.items()}
def setup(W,k,h,fr=False):
 L=eqs3(W,k,h)
 if not fr:L=L[1:]
 return sorted(L,key=lambda z:(order(pivot(z)),norm(z)))
def goals():
 T=[{0:1},diff(tr((1,2,3)),tr((1,3,2)))]
 for i,j in [(1,2),(2,3),(3,1)]:
  T.append(diff(tr((i,j,-i,-j)),{0:2}))
 return T
def test(W,k,h,top,fr=False):
 B={};L=setup(W,k,h,fr)
 def addrow(p):
  while p:
   m=pivot(p);a0=p[m]
   if a0<0:p=neg(p);a0=-a0
   if m not in B:
    B[m]=p;break
   q=B[m];b0=q[m]
   if a0<b0 or a0==b0 and norm(p)<norm(q):
    B[m],p=p,q;q=B[m];a0,b0=b0,a0
   p=diff(p,q,(a0+b0//2)//b0)
   if any(abs(v).bit_length()>100 for v in p.values()):return
 def tidy(p,st=0):
  while True:
   r=[i for i,m in p.items() if i in B and i!=st and (m+B[i][i]//2)//B[i][i]]
   if not r:return p
   i=max(r,key=order)
   p=diff(p,B[i],(p[i]+B[i][i]//2)//B[i][i])
 for i in range(3):
  for z in sorted(L,key=lambda z:(order(pivot(z)),norm(z))):addrow(z)
  for j in sorted(B,key=order):B[j]=tidy(B[j],j)
  V=[tidy(v,None)for v in goals()]
  print('step',i,'vars',len(B),'coef',max(vv.bit_length() for v in B.values()for vv in v.values()),'defects',list(map(norm,V)),flush=True)
  if not any(V[1:]):return
  L=[]
  for j in sorted(B,key=order):
   if order(j)[0]>=top:continue
   if norm(B[j])>120:continue
   for x0 in units[1:]:L.append(times(B[j],x0))
if __name__=='__main__':
 for n in sys.argv[1:]:
  W=gets3(n)
  for k in signlist(W):
   print(n,k,flush=True);test(W,k,1,4)
