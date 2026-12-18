from grid import *
rr=[d*2,B*2,R,shift(R),shift(R,2)]
from collections import defaultdict
def multiply(aa,bb,cap,repeat=False):
 lists=defaultdict(set)
 bforms=set()
 for b in bb:
  for z in forms(b):
   bforms.add(z)
   n=max(1,(len(z)-cap+4+1)//2)
   for k in range(n,len(z)+1): lists[z[:k]].add(z[k:])
 def vals():
  for a in aa:
   for w in forms(a):
    s=inv(w)
    for j in range(1,len(w)+1):
     if s[:j] not in lists:continue
     for z in lists[s[:j]]:
      if z and j<len(w) and z[0]==s[j]:continue
      if z and j<len(w) and z[-1]==s[-1]:continue
      v=w[:len(w)-j]+z
      if 0<len(v)<=cap:yield canon(v)
 return set(vals())
def stats(name,vals,look=True):
 L=sorted(vals,key=lambda u:(len(u),u))
 print(name,len(vals),[(len(u),u) for u in L[:3]],flush=True)
 if look:
  for u in L[:10]:
   if point(u)==(0,0) and len(u)<17:print('small',u,flush=True)
def direct(cap):
 # take any number of d^2 and B^2 surrounding each R
 def close(base,c):
  z={canon(w) for w in base};todo=z
  while todo:
   todo=multiply(todo,rr[:2],c)-z;z|=todo
   if len(z)>5000:return z
  return z
 H=[close([w],cap) for w in rr[2:]]
 for i,h in enumerate(H):stats(i,h,False)
 for j in range(3):
  U=multiply(H[j-2],H[j-1],cap)
  stats(('pair',j),U,False)
  V=close(U,cap)
  stats(('pair closed',j),V,False)
  W=multiply(V,H[j],min(cap,22))
  stats(('triple',j),W,True)
  W=close(W,22)
  stats(('triple closed',j),W,True)
if __name__=='__main__':
 import sys
 direct(int(sys.argv[1]))
