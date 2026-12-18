from polyunit import *
def getbase(W):
 for n,w in enumerate(W):
  for i in range(len(w)):
   v=w[i:]+w[:i]
   for k in sorted(set([len(w)//2,(len(w)+1)//2])):
    for h,(p,q)in enumerate(zip(mat(v[:k]),mat(inv(v[k:])))):
     z=add(p,q,-1)
     if z:yield (n,i,k,h),z
def run(W,top=3):
 base=dict(getbase(W))
 rows=[(p,{(j,0):1}) for j,p in base.items()]
 B={};L={}
 def addrow(p,h):
  while p:
   m=max(p);a=p[m]
   if a<0:p=neg(p);h=neg(h);a=-a
   if m not in B:
    B[m]=p;L[m]=h;break
   q=B[m];g=L[m];b=q[m]
   if a<b or a==b and size(p)<size(q):
    B[m],p=p,q;L[m],h=h,g;q=B[m];g=L[m];a,b=b,a
   z=-((a+b//2)//b)
   p=add(p,q,z);h=addh(h,g,z)
 def addh(h,g,z):
  h=h.copy()
  for k,t in g.items():
   a=h.get(k,0)+t*z
   if a:h[k]=a
   elif k in h:del h[k]
  return h
 def tidy():
  for m in sorted(B):
   p,h=B[m],L[m]
   for k in sorted((j for j in B if j<m),reverse=True):
    a=p.get(k,0)
    if not a:continue
    b=B[k][k];c=(a+b//2)//b
    if c:p=add(p,B[k],-c);h=addh(h,L[k],-c)
   B[m]=p;L[m]=h
 rows.sort(key=lambda q:(max(q[0]),size(q[0])))
 for p,h in rows:addrow(p,h)
 for i in range(8):
  tidy()
  if 0 in B and B[0][0]==1:
   t=L[0];check={}
   for (j,m),v in t.items():check=add(check,base[j],v,m)
   assert check=={0:1}
   return t
  more=[]
  for j in sorted(B):
   if j//D>=top:continue
   for a in X,Y,Z:more.append((times(B[j],a),{(k,m+a):v for (k,m),v in L[j].items()}))
  for p,h in more:addrow(p,h)
 raise ValueError('no certificate')
if __name__=='__main__':
 for arg in sys.argv[1:]:
  t=run(gets(arg))
  print(arg,len(t),len(set(k for k,m in t)),max(m//D for k,m in t),max(abs(v) for v in t.values()))
  with open('unit'+arg+'.txt','w')as f:
   for (k,m),v in sorted(t.items()):print(*k,m//4096%64,m//64%64,m%64,v,file=f)
