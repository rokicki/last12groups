from relatives import *
A=[R,(0,1,-10,-11),S,(0,5,-8,8,-11),(0,1,-6,9,-12),(0,11,-8,11,-2),(0,1,4,11,-2),(0,7,2,-5,1)]
def info(z):
 return sum(1 if x>=0 else -1 for x in z), mag((''.join('+' if i>=0 else '-' for i in z),tuple(i if i>=0 else ~i for i in z)))
def issolved(rels0,wanted={R,S},maxl=8,cap=10000):
 d={w:() for w in rels0}
 todo=list(d)
 for n in range(12):
  if wanted.issubset(d):return n,d
  if len(d)>cap or not todo:break
  new=[]
  for z in todo:
   for r in rels0:
    if len(z)+len(r)>maxl+4 and z!=r:continue
    for u in possible(z,r):
     if not u or len(u)>maxl or u in d:continue
     d[u]=(z,r);new.append(u)
  todo=new
 return -1,d
if __name__=='__main__':
 from math import gcd
 for i,z in enumerate(A):
  print(i,z,info(z),offset(z))
 for i,a in enumerate(A):
  for j,b in enumerate(A[:i]):
   a1,a2=info(a);b1,b2=info(b)
   if gcd(a1,b1)!=1:continue
   n,d=issolved([a,b],maxl=8,cap=800)
   print(i,j,n,len(d),[k for k,v in enumerate(A) if v in d],flush=True)
