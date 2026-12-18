def inv(w):return tuple(~i for i in w[::-1])
def rr(w):
 v=[]
 for i in w:
  if v and v[-1]==~i:v.pop()
  else:v.append(i)
 return tuple(v)
def cr(w):
 v=rr(w)
 while v and v[0]==~v[-1]:v=v[1:-1]
 return v
def shift(w,k):return tuple((i+k)%6 if i>=0 else ~((~i+k)%6) for i in w)
def subst(w,v):return rr(sum((shift(v,i) if i>=0 else shift(inv(v),~i) for i in w),()))
def sym(w):
 for v in (w,inv(w)):
  for k in range(len(w)):
   u=v[k:]+v[:k]
   for i in range(6):yield shift(u,i)
ORIG=(-4,5,5,-1,2)
from heapq import heappush,heappop
def letters(u):return ''.join(chr(97+j) if j>=0 else chr(65+~j) for j in u)
def run(w,rlist,slack=1,opts=40000):
 step={}
 for r in rlist:
  for v in sym(r):
   for k in range(2,len(r)+1):step.setdefault(v[:k],set()).add(inv(v[k:]))
 cap=len(w)+slack
 seen={w:None}
 q=[(len(w),w)]
 while q and len(seen)<opts:
  _,u=heappop(q)
  if not u:
   p=[]
   while seen[u]!=None:
    prev,L,z,t=seen[u];p.append((letters(prev),L,letters(z),letters(t),letters(u)));u=prev
   return p[::-1]
  for i in range(len(u)):
   v=u[i:]+u[:i]
   for j in range(min(len(v),5),1,-1):
    for y in sorted(step.get(v[:j],())):
     h=cr(y+v[j:])
     if len(h)>cap or h in seen:continue
     seen[h]=(u,i,v[:j],y);heappush(q,(len(h),h))
 return None
A=(-1,);B=(-2,5)
def m(w):
 a=(),A,B
 return rr(sum((a[i]if i>0 else inv(a[-i])for i in w),()))
k=(-1,-2,1,1,1,-2,-2,-1)
if __name__=='__main__':
 W=[tuple(map(int,s.split()))for s in open('char1_j.txt').read().splitlines()[1:]]
 L=[cr(m(k)+(-2,))]+[cr(m(w)) for w in W]
 for w in L:
  print(letters(w))
  p=run(w,[ORIG,(0,-6,-1,2),(0,-6,-6,-6,3)],2)
  if p:
   for v in p:print(*v)
  else:print('failed')
