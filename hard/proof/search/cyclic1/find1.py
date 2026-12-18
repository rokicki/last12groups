import numpy as np,ctypes as ct, time,os,sys
from itertools import combinations_with_replacement
from collections import Counter
def words(n):
 def recur(q):
  if len(q)==n:
   if q[0]!=~q[-1] and all(q<=q[k:]+q[:k] for k in range(1,n) if q[k]==q[0]):yield q
   return
  for j in alphabet:
   if C[j] and q[-1]!=~j:
    C[j]-=1;yield from recur(q+(j,));C[j]+=1
 for els in combinations_with_replacement(range(6),(n-5)//2):
  C=Counter([-1,2,-4,5,5]+list(els)+[~i for i in els]);alphabet=sorted(C)
  C[alphabet[0]]-=1
  yield from recur((alphabet[0],))
dll=ct.CDLL('./generate1.so');I=ct.c_int;V=ct.c_void_p
dll.generate.argtypes=[I,V,V,V];dll.generate.restype=None
dll.tests.argtypes=[I,I,I,V,I,V,V,V,V,V];dll.tests.restype=None
def load(name):
 M=np.load('mul'+name+'.npy',mmap_mode='r');Y=np.load('vars'+name+'.npy')
 N=len(M)
 path='ordgen'+name+'.npy'
 if os.path.exists(path):s=np.load(path)
 else:
  s=np.zeros(N,np.int32);dll.generate(N,M.ctypes.data,Y.ctypes.data,s.ctypes.data);np.save(path,s)
 assert s[1]==N
 print(name,'orders',Counter(s.tolist()).most_common(15),flush=True)
 g=(s==N)
 for k in range(1,6):g&=Y[0]<=Y[k]
 out=np.where(g)[0].astype(np.int32)
 print(name,'choice count',len(out),flush=True)
 return M,Y,out
def go(W,data):
 M,Y,G=data;k=np.zeros(len(W),np.int32);best=np.zeros_like(k)
 dll.tests(len(W),len(G),W.shape[1],W.ctypes.data,len(M),M.ctypes.data,Y.ctypes.data,G.ctypes.data,k.ctypes.data,best.ctypes.data)
 return k,best
if __name__=='__main__':
 g=load('A');h=load('B')
 for n in map(int,sys.argv[1:]):
  W=np.array(list(words(n)),np.int16);print('starting',n,W.shape,flush=True)
  a,b=go(W,g)
  W=W[a>0];av=a[a>0];bv=b[a>0]
  print('A subset',W.shape,Counter(av.tolist()).most_common(12),flush=True)
  c,d=go(W,h)
  print('both',sum(c>0),Counter(c.tolist()).most_common(12),flush=True)
  with open('hits1_'+str(n)+'.txt','w')as o:
   for idx in np.where(c>0)[0]:print(*W[idx],av[idx],c[idx],bv[idx],d[idx],file=o)
