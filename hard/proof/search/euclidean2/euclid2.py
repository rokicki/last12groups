"""The relative form over the p,d Euclidean triangle group for N of class 2."""
from triangle import inv,red,norm,z,T
from kcover import initial
W='ABABabaBABaBAbABAbABaBABabaBab'
# Units wrt basis 1,e with e^2=e-1
class H(tuple):
 def __new__(c,i=0,j=0,r=0):return tuple.__new__(c,(i,j,r%6))
 def __mul__(s,t):
  u,v,k=s;x,y,r=t
  for j in range(k):x,y=-y,x+y
  return H(u+x,v+y,k+r)
 def power(s,n):
  assert n>=0
  a=one
  for i in range(n):a=a*s
  return a
 def __invert__(s):
  u,v,r=s;t=H(0,0,-r)
  return t*H(-u,-v,0)
 def __str__(s):
  u,v,k=s
  return ('1'if s==one else 'd' if s==d else 'p' if s==p else 'P' if s==~p else str((u,v,k)))
one=H();p=H(0,0,2);d=H(1,0,3)
assert d*d==one and p.power(3)==one and (p*d).power(6)==one

def reduce(w,lg=None):
 # r = d y has order three and commutes with d
 s=[]
 for h in w:
  if isinstance(h,H):
   if s and isinstance(s[-1],H):h=s.pop()*h
   if h!=one:s.append(h)
  else:
   h=h%3
   t=one
   if s and s[-1]==d:t=s.pop()
   if s and isinstance(s[-1],int):h=(s.pop()+h)%3
   if h:s.append(h)
   if t!=one:
    if s and isinstance(s[-1],H):t=s.pop()*t
    if t!=one:s.append(t)
 return s
def cr(w):
 s=reduce(w)
 if len(s)<2:return s
 for i in range(3*len(s)+10):
  if len(s)<2:break
  if isinstance(s[0],int) and isinstance(s[-1],H) and d not in s:break
  s=reduce(s[1:]+s[:1])
 return s
def rel(w):
 y=[1,d];b=[~p]+y
 return cr([e for i in w for e in {'a':[p],'A':[~p],'b':b,'B':[d,2,p]}[i]])
def fmt(w):return ' '.join((str(j)if isinstance(j,H)else 'r'if j==1 else 'R')for j in w)
if __name__=='__main__':
 for v in ['ab','bbb','abaB','abaB'*6,W,initial(4)]:
  w=rel(v)
  print(v,len(w),fmt(w))
