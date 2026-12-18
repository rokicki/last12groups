from fib5 import *
def aut(n):
 for k in range(n):
  a=k+1
  for i in range(4**(n-1)):
   s=i;m=[]
   for j in range(n):
    if j==k:m.append((j+1,));continue
    m.append(((-a,) if s&1 else ())+(j+1,)+((a,) if s&2 else ()))
    s>>=2
   if 0<i<4**(n-1)-1:yield tuple(m)
def ways(n):
 if n not in CC:CC[n]=list(aut(n))
 return CC[n]
CC={}
def count(w):
 return sum(len(i) for i in w)
def act(w,g):
 return tuple(cyc(apply(x,g)) for x in w)
def minw(w,n=5):
 basis=base[:n]
 while True:
  best=count(w);b=None;gen=None
  for g in ways(n):
   v=act(w,g);size=count(v)
   if size<best:b=v;best=size;gen=g
  if b is None:return basis,w
  basis=tuple(apply(x,gen) for x in basis)
  w=b
def string(w):
 return ' '.join(map(text,w))
def cut(w,n=5):
 yield from ()
def show(i):
 w=tuple(cyc(R(i+j)) for j in range(6))
 b,q=minw(w)
 print(i,count(w),count(q),string(q),'|',string(b))
if __name__=='__main__':
 for i in range(-12,-6):show(i)
