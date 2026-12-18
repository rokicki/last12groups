from collections import Counter
import itertools
def inv(w):return tuple(-i for i in w[::-1])
def red(w):
 s=[]
 for i in w:
  if s and i==-s[-1]:s.pop()
  else:s.append(i)
 return tuple(s)
def cyc(w):
 w=red(w)
 while w and w[0]==-w[-1]:w=w[1:-1]
 return w
def prod(*args):return red(sum(args,()))
def apply(w,gens):
 return red(j for i in w for j in (gens[i-1] if i>0 else inv(gens[-i-1])))
phi=((2,),(3,),(4,),(5,),(-3,-1,2,5))
psi=((1,4,-5,-2),(1,),(2,),(3,),(4,))
base=tuple((i,) for i in range(1,6))
assert tuple(apply(x,psi) for x in phi)==base
def rot(w,i=1):return w[i:]+w[:i]
def canon(w):
 w=cyc(w)
 return min((rot(v,i)for i in range(len(w)) for v in [w,inv(w)]),default=())
def text(w):return ''.join(' abcde'[i] if i>0 else ' ABCDE'[-i] for i in w)
def shift(w,i):
 for j in range(abs(i)):
  w=apply(w,phi if i>0 else psi)
 return w
def y(i):return shift((1,),i)
def P(i):return prod(*(y(j) for j in range(i,i+12,2)))
def R(i):return prod(P(i),inv(P(i+1)))
def S(i):return prod(P(i),y(i+12),inv(P(i)),inv(y(i)))
def printrel(i):
 print(i,'P',len(P(i)),text(P(i)) if len(P(i))<40 else '',len(cyc(P(i))),'R',len(R(i)),len(cyc(R(i))),text(cyc(R(i))) if len(cyc(R(i)))<65 else '','S',len(cyc(S(i))))
if __name__=='__main__':
 for i in range(-14,8):printrel(i)
