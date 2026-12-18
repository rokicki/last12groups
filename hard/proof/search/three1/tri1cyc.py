"""Candidate cyclic presentations of J in three generators."""
from find1 import np,ct,go,dll,sys,combinations_with_replacement,Counter
from pathlib import Path
from itertools import permutations
r0=(0,0,0,-2,-3,1,-3)
def words(n):
 def recur(q):
  if len(q)==n:
   if q[0]!=~q[-1] and all(q<=q[k:]+q[:k]for k in range(1,n)if q[k]==q[0]):yield q
   return
  for j in alphabet:
   if C[j] and q[-1]!=~j:
    C[j]-=1;yield from recur(q+(j,));C[j]+=1
 for els in combinations_with_replacement(range(3),(n-5)//2):
  C=Counter([0,0,0,-3,-3]+list(els)+[~i for i in els])
  alphabet=sorted(C)
  C[alphabet[0]]-=1
  yield from recur((alphabet[0],))
def loadtri(name,which,red=False):
 M=np.load('mul'+name+'.npy',mmap_mode='r')
 V=np.load('vars'+name+'.npy')
 N=len(M);I=V[0]
 if which=='t':
  y=V[2]
 elif which=='a':
  y=np.full(N,-1,np.int32);y[0]=0;u=np.array([0])
  while len(u):
   a=np.hstack([M[g,u] for g in range(1,7)])
   b=np.hstack([M[1+(g+1)%6,y[u]] for g in range(1,7)])
   u=np.unique(a[y[a]<0])
   y[a]=b
  assert np.all(y>=0)
  for g in range(1,7):assert np.all(y[M[g]]==M[1+(g+1)%6,y])
 assert np.all(y[y[y]]==I)
 Z=[I,y,y[y]]*2
 Y=np.ascontiguousarray(Z+[V[-1,j]for j in Z[::-1]],np.uint16)
 s=np.zeros(N,np.int32)
 dll.generate(N,M.ctypes.data,Y.ctypes.data,s.ctypes.data)
 assert s[1]==N
 use=(s==N)&(I<=y)&(I<=y[y])
 # Inner automorphisms by fixed elements respect the shift.
 fixed=I[y==I]
 for h in fixed:
  use&=(I<=M[V[-1,h],M[I,h]])
  use&=(I<=y[M[V[-1,h],M[I,h]]])
  use&=(I<=y[y[M[V[-1,h],M[I,h]]]])
 out=np.where(use)[0].astype(np.int32)
 result=M,Y,out
 print(name,which,'generators',sum(s==N),'fixed',len(fixed),'reps',len(out),'known',go(np.array([r0],np.int16),result),flush=True)
 return result
def letter(w):return ''.join('abcCBA'[i]for i in w)
def shift(w,k=1):return tuple((i+k)%3 if i>=0 else ~((~i+k)%3) for i in w)
def inverse(w):return tuple(~i for i in w[::-1])
def rotate(w,i):return w[i:]+w[:i]
def sym(w):return {rotate(shift(z,k),i)for z in (w,inverse(w))for k in range(3)for i in range(len(w))}
def pieces(w):
 Z=list(sym(w));l=len(w)
 L=[max(k for k in range(l+1)if sum(z[:k]==rotate(w,i)[:k]for z in Z)>1) for i in range(l)]
 P=[]
 for i in range(l):
  j=i;t=0
  while j<i+l:t+=1;j+=L[j%l]
  P.append(t)
 return min(P),max(L)
if __name__=='__main__':
 t1=loadtri('A','t');t2=loadtri('B','t')
 a1=loadtri('A','a');a2=loadtri('B','a')
 for n in map(int,sys.argv[1:]):
  W=np.ascontiguousarray(list(words(n)),np.int16)
  print('N',n,len(W),flush=True)
  a,b=go(W,t1);e,f=go(W,a1)
  v=(a>0)&(e>0)
  W=W[v];a,b,e,f=(j[v]for j in (a,b,e,f))
  c,d=go(W,t2);g,h=go(W,a2)
  print('A both',len(W),'B t,a',sum(c!=0),sum(g!=0),'combined',sum((c!=0)|(g!=0)),flush=True)
  stats=Counter()
  with open('three'+str(n)+'.txt','w')as fout:
   for i in np.where((c>0)|(g>0))[0]:
    w=tuple(map(int,W[i]));print(*w,a[i],b[i],c[i],d[i],e[i],f[i],g[i],h[i],*pieces(w),file=fout)
    stats[(a[i],c[i],e[i],g[i])]+=1
  print('counts',stats.most_common(6),flush=True)
