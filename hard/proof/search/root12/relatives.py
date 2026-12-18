from rel5 import *
from collections import defaultdict,Counter
def invv(w):return tuple(~i for i in w[::-1])
def sh(i,a):return (i+a)%12 if i>=0 else ~((~i+a)%12)
def shw(w,a):return tuple(sh(i,a) for i in w)
def normalize(w):
 if not w:return w
 def vals():
  for z in (w,invv(w)):
   for j,i in enumerate(z):
    if i>=0:yield shw(z[j:]+z[:j],-i)
 return max(vals(),key=lambda v:(v[1]>=0,sum(i>=0 for i in v),tuple(-j if j>=0 else -100+j for j in v)))
def reduce(w,cyc=True):
 a=[]
 for i in w:
  if a and i==~a[-1]:a.pop()
  else:a.append(i)
 while cyc and len(a)>1 and a[0]==~a[-1]:a=a[1:-1]
 return tuple(a)
def word(w,k=3):
 i=0;A=[]
 for c in w:
  if c=='x':A.append(i);i=(i+k)%12
  elif c=='X':i=(i-k)%12;A.append(~i)
  else:i=(i+dict(s=1,S=-1,t=2,T=-2)[c])%12
 assert i==0,(w,i)
 return normalize(reduce(A))
def words(Y,k,w=(),g=e):
 if not k:yield w,g;return
 for i in range(-12,12) if w else [0]:
  if w and i==~w[-1]:continue
  yield from words(Y,k-1,w+(i,),g*Y[i])
def rels(y,n):
 Y=conjug(y)
 Y+=[~v for v in Y[::-1]]
 last=defaultdict(list)
 def product(k,w=(),g=e):
  if k==0:last[g].append(w);return
  for i in range(-12,12):
   if w and i==~w[-1]:continue
   product(k-1,w+(i,),g*Y[i])
 product(n//2)
 R=set()
 for w,g in words(Y,(n+1)//2):
  for r in last.get(g,()):
   v=reduce(w+invv(r))
   if len(v)==n:R.add(normalize(v))
 return sorted(R)
R=word('xxxttXt'); S=word('xTXXtxtXs')
def view(z):
 return ' '.join(str(i) if i>=0 else '-'+str(~i) for i in z)
def offset(z,k=3):
 out=[]
 for i,j in zip(z,z[1:]+z[:1]):
  e=(i+k if i>=0 else ~i)
  a=j if j>=0 else ~j+k
  d=(a-e+6)%12-6
  out.append(('x' if i>=0 else 'X')+('s'*d if d>=0 else 'S'*(-d)))
 return ''.join(out)
def rows(z):
 for w in (z,invv(z)):
  for a in range(len(w)):
   yield w[a:]+w[:a]
def possible(z,r):
 for a in rows(z):
  for b in rows(r):
   if (a[0]>=0)!=(b[0]>=0):continue
   delta=a[0]-b[0] if a[0]>=0 else b[0]-a[0]
   c=shw(b,delta)
   yield normalize(reduce(invv(c[1:])+a[1:]))
def derive(wanted,maxlen=8,depth=6):
 d={R:(),S:()}
 todo=[R,S]
 for n in range(depth):
  print('at',n,len(todo),'missing',len(wanted-set(d)),flush=True)
  new=[]
  for z in todo:
   for r in (R,S):
    for u in possible(z,r):
     if not u or len(u)>maxlen or u in d:continue
     d[u]=(z,r);new.append(u)
  todo=new
  if len(d)>50000:break
 return d
if __name__=='__main__':
 print('R,S',R,S)
 L={k:rels(y,k) for k in range(3,7)}
 W=set().union(*L.values())
 print(Counter(map(len,W)))
 d=derive(W,7)
 for n in L:
  for w in L[n]:
   print('*' if w in d else '-',view(w),offset(w),d.get(w))
