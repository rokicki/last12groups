from trelim import *
def test(W,k,h,top,fr=False):
 B={};L=setup(W,k,h,fr)
 def tidy(p):
  r={i for i in p if i in B}
  while r:
   i=max(r,key=order)
   r.remove(i)
   if i in p:
    c=p[i]
    p=diff(p,B[i],c)
    r.update(j for j in B[i] if j!=i and j in B)
  return p
 for i in range(8):
  while True:
   r=[tidy(p) for p in L]
   L=[p for p in r if p]
   cand=sorted([p for p in L if abs(p[pivot(p)])==1],key=lambda p: (norm(p),order(pivot(p))))
   change=False
   for p in cand:
    p=tidy(p)
    if not p:continue
    j=pivot(p)
    if abs(p[j])!=1:continue
    B[j]=p if p[j]==1 else neg(p);change=True
   if not change:break
  for j in sorted(B,key=order):
   p=B.pop(j)
   B[j]=tidy(p)
  V=[tidy(v)for v in goals()]
  print('step',i,'vars',len(B),'remain',len(L),'coef',max(vv.bit_length() for v in B.values()for vv in v.values()),'defects',list(map(norm,V)),flush=True)
  if not any(V[1:]):return
  for j in sorted(B,key=order):
   if order(j)[0]>=top:continue
   if norm(B[j])>120:continue
   for x0 in units[1:]:L.append(times(B[j],x0))
  if i==7:print(sorted(set(str(sing(p))[:140]for p in L))[:2])
if __name__=='__main__':
 for n in sys.argv[1:]:
  W=gets3(n)
  for k in signlist(W):
   print(n,k,flush=True);test(W,k,1,4)
