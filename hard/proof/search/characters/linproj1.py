from itertools import permutations,combinations
import sympy as s
w=s.Symbol('w')
def red(p):return s.rem(s.expand(p),w**2-w+1,w)
def linear(b):
 L=[]
 for i,j,k in permutations(range(3)):
  c=b[i]*b[j]*(b[j]-b[i])
  if (j-i)%3==2:c=-c
  a=[0]*5
  a[i]=b[i]**2*(b[j]-b[i])
  a[j]=(b[j]**2-b[i]**2)*b[j]
  a[3+(int((j-i)%3==1))]=(b[k]**2*b[j]-b[i]**2*b[k])*c
  L.append(a)
 return s.Matrix(L)
if __name__=='__main__':
 from math import gcd
 for a in [(0,1,2),(0,1,3),(0,1,4),(0,2,4)]:
  M=linear([red(w**j)for j in a]).applyfunc(red)
  print(a,'ranks',M.subs(w,324).applyfunc(lambda x:x%1009).rank(),M.subs(w,s.exp(s.pi*s.I/3).expand(complex=True)).rank())
  for k in range(5,2,-1):
   d=[]
   for ids in combinations(range(6),k):
    for js in combinations(range(5),k):
     p=red(M.extract(ids,js).det(method='domain-ge'));q=red(p*p.subs(w,1-w))
     if q:d.append(int(q))
   if d:print(k,len(d),s.factorint(gcd(*d)));break
  print(M)
