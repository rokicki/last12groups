from white5 import *
def elim(w,i,k,n):
 j=next(j for j,a in enumerate(w[i]) if abs(a)==k)
 r=rot(w[i],j)
 sub=inv(r[1:]) if r[0]>0 else r[1:]
 change=tuple((j,) if j!=n or k==n else (k,) for j in range(1,n+1))
 gens=tuple(change[j-1] if j!=k else apply(sub,change) for j in range(1,n+1))
 return act(w[:i]+w[i+1:],gens)
def eliminations(w,n):
 for i,r in enumerate(w):
  for k,f in Counter(map(abs,r)).items():
   if f==1:yield elim(w,i,k,n)
def mul(w,j):
 sub=w[j]
 for i,r in enumerate(w):
  if i==j:continue
  for k,m in enumerate(r):
   for e in [sub,inv(sub)]:
    for p,g in enumerate(e):
     if g!=-m:continue
     v=cyc(prod(rot(r,k+1),rot(e,p)))
     if len(v)<=len(r):yield w[:i]+(v,)+w[i+1:]
def descend(w,n):
 while True:
  _,w=minw(w,n);v=min((s for j in range(len(w)) for s in mul(w,j)),key=count,default=None)
  if v is None or count(v)==count(w):return w
  w=v
def clean(w,n):
 return tuple(sorted(canon(r) for r in w))
def test():
 w=descend(tuple(cyc(R(j)) for j in range(-10,-4)),5)
 print('start',count(w),string(w))
 v=[w]
 for n in range(5,1,-1):
  seen=set()
  for t in v:
   for y in eliminations(t,n):
    g=descend(y,n-1);seen.add(clean(g,n-1))
  print(n-1,'how many',len(seen))
  v=sorted(seen,key=count)
  for g in v[:5]:print(count(g),string(g))
if __name__=='__main__':test()
