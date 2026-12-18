"""Fricke character equations for small presentations on three generators."""
from polyunit import inv,gets
from functools import lru_cache
from itertools import product
import sys,subprocess,time
from pathlib import Path
units=(0,)+tuple(1<<(5*i)for i in range(7))
_,a,b,c,d,e,f,g=units
def prod(X,Y):
 ans={}
 for i,v in X.items():
  for j,t in Y.items():
   k=i+j
   ans[k]=ans.get(k,0)+v*t
 return {k:v for k,v in ans.items() if v}
def diff(X,Y,w=1):
 z=X.copy()
 for i,v in Y.items():
  z[i]=z.get(i,0)-w*v
  if not z[i]:del z[i]
 return z
def times(Z,k):return {j+k:x for j,x in Z.items()}
@lru_cache(None)
def tr(w):
 if not w:return {0:2}
 v=min(w[i:]+w[:i]for i in range(len(w)))
 if v!=w:return tr(v)
 for i in range(len(w)):
  if w[i]==-w[i-1]:
   return tr(w[i+1:]+w[:i-1]) if i else tr(w[1:-1])
 if w[0]<0:
  return diff(times(tr(w[1:]),units[-w[0]]),tr((-w[0],)+w[1:]))
 if len(w)==1:return {units[w[0]]:1}
 for i,t in enumerate(w):
  for j in range(i+1,len(w)):
   if t!=w[j]:continue
   U=w[i+1:j];V=w[j+1:]+w[:i]
   return diff(prod(tr((t,)+U),tr((t,)+V)),tr(inv(U)+V))
 if len(w)==2:return {{(1,2):d,(2,3):e,(1,3):f}[w]:1}
 if w==(1,2,3):return {g:1}
 assert w==(1,3,2)
 return {a+e:1,b+f:1,c+d:1,a+b+c:-1,g:-1}
Q={2*j:1 for j in (a,b,c,d,e,f)}
Q.update({d+e+f:1,a+b+d:-1,b+c+e:-1,c+a+f:-1,0:-4})
FR=diff(Q,times(tr((1,3,2)),g))
def signlist(W):
 P=[sum(1<<j for j,w in enumerate(W) if sum(abs(x)==i for x in w)%2) for i in [1,2,3]]
 V={0}
 for b0 in P:V|={j^b0 for j in V}
 for k in range(1<<len(W)):
  if k==min(k^j for j in V):yield k
def eqs3(W,mask,H):
 L= [FR]
 added=set()
 for j,w in enumerate(W):
  for i in range(len(w)):
   v=w[i:]+w[:i]
   for aa in [len(w)//2,(len(w)+1)//2]:
    for n in range(H+1):
     for x in product((1,2,3),repeat=n):
      p=diff(tr(v[:aa]+x),tr(inv(v[aa:])+x),-1 if mask>>j&1 else 1)
      if not p:continue
      key=tuple(sorted(p.items()))
      if key in added:continue
      added.add(key);L.append(p)
 return L
def unpack(i):return [(i>>(5*j))&31 for j in range(7)]
def sing(p):
 s=''
 for i,r in p.items():
  l='*'.join(c+(('^'+str(k))if k>1 else '') for c,k in zip('abcdefg',unpack(i)) if k)
  s+=('+'if r>0 and s else '')+str(r)+('*'+l if l else '')
 return s or '0'
def run(n,p,H=1):
 W=gets3(n)
 for mask in signlist(W):
  ts=time.time()
  L=eqs3(W,mask,H)
  S='ring r='+str(p)+',(a,b,c,d,e,f,g),dp;\noption(redSB);\nideal I='+',\n'.join(sing(j)for j in L)+';\nideal J=std(I);\nsize(J);dim(J);vdim(J);\nJ;\nquit;\n'
  name='trace'+n+'m'+str(mask)+'p'+str(p)
  Path(name+'.sing').write_text(S)
  try:
   q=subprocess.run(['Singular','-q'],input=S,text=True,capture_output=True,timeout=60)
   z=q.stdout+q.stderr
   Path(name+'.out').write_text(z)
   print(n,mask,p,len(L),round(time.time()-ts,2),z[:102].replace('\n',' '),flush=True)
  except subprocess.TimeoutExpired:print('timeout',n,mask,p,flush=True)
def gets3(n):
 R=[tuple(map(int,s.split()))for s in open('char'+n+'.txt').read().splitlines()[1:]]
 assert max(abs(i) for r in R for i in r)==3
 return R
if __name__=='__main__':
 for n in sys.argv[1:]:
  run(n,1009);run(n,0)
