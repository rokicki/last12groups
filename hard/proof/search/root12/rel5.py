import numpy as np
from itertools import product
import rep5
I=np.arange(len(rep5.s))
class Elem:
 def __init__(self,p):self.p=p
 def __hash__(self):return hash(self.p.tobytes())
 def __eq__(self,o):return np.array_equal(self.p,o.p)
 def __mul__(self,b):return Elem(b.p[self.p])
 def __invert__(self):return Elem(np.argsort(self.p))
 def __truediv__(self,b):return self*~b
 def __pow__(self,n):
  if n<0:return (~self)**(-n)
  a=e
  for i in range(n):a=a*self
  return a
 def order(self):
  h=self;j=1
  while h!=e:h=h*self;j+=1
  return j
e=Elem(I);s=Elem(np.array(rep5.s)-1);x=Elem(np.array(rep5.x)-1);y=x/s**3
def conjug(g):return [s**i*g/s**i for i in range(12)]
def short(u):
 Y=conjug(u)
 assert Y[0]!=e
 right={}
 for i,j in product(range(12),repeat=2):
  right.setdefault(Y[i]*Y[j],[]).append((i,j))
 for b,c in product(range(12),repeat=2):
  t=Y[0]*Y[b]*Y[c]
  for r in right.get(t,[]): yield ('+++--',(0,b,c,r[1],r[0]))
  for j in range(12):
   t=Y[0]*Y[b]/Y[j]*Y[c]
   if t in Y:yield ('++-+-',(0,b,j,c,Y.index(t)))
def mag(w):
  s,a=w
  z=np.exp(2j*np.pi*np.arange(12)/12)
  t=sum((1 if i=='+' else -1)*z**k for i,k in zip(s,a))
  return round(abs(np.prod(t)))
if __name__=='__main__':
 for u in [y,~y,y/s**6]:
  ls=list(short(u))
  print(u.order(),len(ls))
  for w in ls[:24]:print(mag(w),w)
