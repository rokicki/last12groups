from irreps5 import *
import ctypes as ct
import math,time
path=ct.CDLL('./minor.so')
fn=path.minor5
IT=ct.c_int;VP=ct.c_void_p
fn.restype=IT;fn.argtypes=[IT,VP,VP,VP,VP,IT]
rng=np.random.default_rng(107)
def minors(A,lim=15):
 d=A.shape[1]//6;C=np.arange(6*d,dtype=np.int32);R=np.arange(len(rels)*d,dtype=np.int32)
 buf=ct.create_string_buffer(4000);g=0
 assert A.flags.c_contiguous and A.dtype==np.int16 and len(rels)==30
 for j in range(lim):
  if j:rng.shuffle(R);rng.shuffle(C)
  r=fn(d,A.ctypes.data,R.ctypes.data,C.ctypes.data,ct.addressof(buf),len(buf))
  if r!=5*d:return 'rank',r
  n=int(buf.value)
  assert n>0
  while n%3==0:n//=3
  g=math.gcd(g,n)
  if g==1:break
 return g,j+1
if __name__=='__main__':
 if not __debug__: raise RuntimeError("Run without -O")
 st=time.time();counts=Counter();iters=Counter();dims=Counter()
 for j,(v,t,z) in enumerate(reps()):
  dims[3**len(t)]+=1
  sol,h=minors(np.ascontiguousarray(find(v,t,z)))
  counts[sol]+=1;iters[h]+=1
  if sol!=1:print('CHECK',j,v,z,sol,h,flush=True)
  if j%100==0:print('step',j,round(time.time()-st,3),counts,iters,flush=True)
 print('final',round(time.time()-st,3),counts,iters)

 assert dims=={1:364,9:1521,27:195} and counts=={1:2080}
 assert 1+2*sum(k*k*v for k,v in dims.items())==3**12
 print("PASS  every nontrivial representation at every prime other than 3")
