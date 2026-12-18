import numpy as np,ctypes as ct
from altgen1 import records
from collections import Counter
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
dll=ct.CDLL('./sub1.so');dll.sub.argtypes=[ct.c_int,ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_char_p];dll.sub.restype=None
def run(perm,states,w):
 P=np.ascontiguousarray(perm[Y[:,states]])
 R=np.array([k%12 for k in w],dtype=np.int32)
 n=P.shape[1];assert P.shape==(12,n)
 out=ct.create_string_buffer(2000)
 dll.sub(n,len(w),P.ctypes.data,R.ctypes.data,out)
 return int(out.value)
def genpair(n):
 for j,((w,info),line) in enumerate(zip(records(n),open('ab1'+str(n)+'.txt'))):
  if int(line.split()[1])==1331:
   if info[:2]!=(5,1):continue
   yield j,w,info
if __name__=='__main__':
 for n in [5,7,9]:
  W=list(genpair(n));print(n,len(W),flush=True)
  for size in [2160,360,216]:
   A=action(size)
   expected=run(A,1,(-4,5,5,-1,2))
   out=[run(A,i[-1],w) for j,w,i in W]
   W=[s for s,z in zip(W,out) if z==expected]
   print('size',size,'index',len(M)//size,'expected',expected,'kept',len(W), [w[0] for w in W][:35],flush=True)
   with open('keep'+str(n)+str(size)+'.txt','w') as f:
    for j,w,i in W: print(j,*w,*i,file=f)
