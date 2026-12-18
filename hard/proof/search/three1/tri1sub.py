from tri1cyc import *
M=np.load('mulB.npy',mmap_mode='r')
Y=np.load('varsB.npy')
S=np.load('ordgenB.npy')
def subgroup(size):
 g=np.where(S==size)[0][0]
 a={0};b=[0]
 for u in b:
  for v in M[Y[:6,g],u]:
   if v not in a:a.add(v);b.append(int(v))
 assert len(b)==size
 return np.array(b)
def action(size):
 h=subgroup(size)
 perm=np.full(len(M),-1,dtype=int);reps=[]
 for k in range(len(M)):
  if perm[k]<0:perm[M[k,h]]=len(reps);reps.append(k)
 assert size*len(reps)==len(M)
 return np.require(perm[M[:,reps]],dtype=np.int32,requirements='C')

from functools import lru_cache
from collections import defaultdict
dll3=ct.CDLL('./tritest.so');dll3.sub.argtypes=[ct.c_int,ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_char_p];dll3.sub.restype=None
def run(perm,shiftgen,states,w):
 P=np.ascontiguousarray(perm[shiftgen[:,states]])
 R=np.array([k%12 for k in w],dtype=np.int32)
 n=P.shape[1];assert P.shape==(12,n)
 out=ct.create_string_buffer(2000)
 dll3.sub(n,len(w),P.ctypes.data,R.ctypes.data,out)
 return int(out.value)
def source(n):
 for row,a in zip(open('three'+str(n)+'.txt'),open('t3ab'+str(n))):
  x=list(map(int,row.split()));i,t=map(int,a.split())
  if t==1331 and x[n:n+8:2]==[10,6,10,6]:yield (n,i),tuple(x[:n]),tuple(x[n+1:n+8:2]),tuple(x[-2:])
def reps(tab,w):
 M,Y,G=tab
 t=np.zeros(len(G),np.int32)
 for b in w:t=M[Y[b,G],t]
 return G[t==0]
def runmany(t,W):
 for h in [2160,360,216]:
  A=action(h)
  indices=sorted([run(A,t[1],j,r0)for j in reps(t,r0)])
  print('index',15120//h,'known',indices,flush=True)
  first=[j for j in W if run(A,t[1],j[2][1],j[1]) in indices]
  W=first if len(set(indices))==1 else [j for j in first if sorted([run(A,t[1],k,j[1])for k in reps(t,j[1])])==indices]
  print('kept',len(W),Counter(k[0][0] for k in W),Counter(k[-1][0]for k in W),flush=True)
  with open('trikeep'+str(h)+'.txt','w')as f:
   for (n,i),w,K,U in W:print(n,i,letter(w),*K,*U,file=f)
 return W
if __name__=='__main__':
 t=loadtri('B','t')
 W=[k for n in map(int,sys.argv[1:])for k in source(n)]
 runmany(t,W)
