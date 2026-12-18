from torus import *
from collections import Counter
def fluxes(w):
 p=0;x=[];y=[]
 for i in w:
  a=1 if i.lower()=='x' else 11
  if i.isupper():p=(p-a)%19
  (x if a==1 else y).append(p)
  if i.islower():p=(p+a)%19
 assert p==0
 return [[z for z,k in Counter(b).items() if k%2] for b in [x,y]]
def cycle(c,k):return (c<<k | c>>(19-k))&0x7ffff
def pack(l):return sum(1<<j for j in l)
def show(c):return ''.join('x' if (c>>k)&1 else '.' for k in range(19))
Zs=[]
for j in range(3):
 w=shift(R,j)
 u,v=fluxes(w)
 Zs.append((pack(u),pack(v)))
 print(j,point(w),len(u),len(v),show(pack(u)),show(pack(v)))
for i,(a,b) in enumerate(Zs):
 for k in range(19):
  for c,d in Zs:
   if (a^cycle(c,k)).bit_count()<=2:
    print('lo',i,k,show(a^cycle(c,k)),show(b^cycle(d,k)))
def faces(u,v):
 # boundary x +(1)^v(11), v -v^1
 for j in range(1<<19):
  if j^cycle(j,1)==v and j^cycle(j,11)==u:return j
if __name__=='__main__':
 A,B,C=Zs
 res=[]
 for i in range(19):
  for j in range(19):
   u,v=[a^cycle(b,i)^cycle(c,j) for a,b,c in zip(A,B,C)]
   # choose odd parity to enforce odd area
   for t in [0,1]:
    z=t
    for k in range(1,19):
     if ((z>>(k-1))^(v>>k))&1:z|=1<<k
    assert z^cycle(z,11)==u
    if z.bit_count()%2==1:res.append((z.bit_count(),i,j,show(z)))
 print(sorted(res)[:15])
