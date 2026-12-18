import sympy as s
import sys
a,b,c=s.symbols('a b c')
# Basis I,X,Y,XY. YX=(c-ab)I+b X+aY-XY. XYX=cX+Y-bI.
def mult(u,l):
 p,q,r,t=u
 if l=='x':v=(-q+(c-a*b)*r-b*t,p+a*q+b*r+c*t,a*r+t,-r)
 else:v=(-r,-t,p+b*r,q+b*t)
 return v
def mat(w,mod=True):
 u=1,0,0,0
 for l in w:
  v=mult(u,l.lower())
  if l.isupper():
   u=tuple((a if l=='X' else b)*t-h for t,h in zip(u,v))
  else:u=v
  if mod:u=tuple(reduce(t) for t in u)
  else:u=tuple(s.expand(t)for t in u)
 return u
def reduce(f):
 return s.rem(s.expand(f),c**2-a*b*c+a*a+b*b-2,c)
def tr(w,mod=True):
 p,q,r,t=mat(w,mod);h=2*p+q*a+r*b+t*c
 return s.factor(reduce(h)if mod else h)
if __name__=='__main__':
 for w in sys.argv[1:]:
  print(w,'tr',tr(w))
  if len(w)<10:print('all',tr(w,False),'mat',list(map(s.factor,mat(w))))
