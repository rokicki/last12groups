from tri1cyc import *
from tri1sub import reps
from functools import lru_cache
from heapq import heappush,heappop
from collections import defaultdict
def candidates():
 bad=set(int(i.split()[0])for i in open('t3sl.out'))
 for i,s in enumerate(open('trikeep216.txt')):
  if i in bad:continue
  n,j,w,a,b,*rest=s.split()
  yield int(n),int(j),tuple('abcCBA'.index(c)if c.islower()else ~'ABC'.index(c) for c in w),(int(a),int(b)),int(rest[-2])
def rr(w):
 z=[]
 for j in w:
  if z and j==~z[-1]:z.pop()
  else:z.append(j)
 return tuple(z)
def cr(w):
 w=rr(w)
 while w and w[0]==~w[-1]:w=w[1:-1]
 return w
def subst(w,h):
 return rr(sum((shift(h,i) if i>=0 else shift(inverse(h),~i) for i in w),()))
def normalize(w):
 w=cr(w)
 if not w:return ()
 return min(sym(w))
def solve(w,r,slack=0,budget=5000,greedy=0):
 w=cr(w)
 if not w:return True
 R=defaultdict(set)
 for u in sym(r):
  for i in range(2 if not greedy else len(r)//2+1,len(r)+1):R[u[:i]].add(inverse(u[i:]))
 heap=[(len(w),w)];S={w};cap=len(w)+slack
 while heap and len(S)<budget:
  k,z=heappop(heap)
  for i in range(len(z)):
   t=z[i:]+z[:i]
   for j in range(min(len(z),len(r)),max(1,(len(r)+len(z)-cap-1)//2),-1):
    for u in R.get(t[:j],()):
     h=cr(u+t[j:])
     if not h:return True
     if len(h)>cap or not h or h in S:continue
     heappush(heap,(len(h),h));S.add(h)
 return False
def findpaths(src,a,b,t1,t2,depth,cap=100):
 z1,z2=[allowed(n,src) for n in ('A','B')]
 f=ct.CDLL('./triword.so').candidates
 V=ct.c_void_p;I=ct.c_int
 f.argtypes=[I,I,I,I,V,V,V,I,I,V,V,V,V];f.restype=I
 out=np.empty((cap,depth+1),np.int8)
 k=f(depth,cap,a,len(t1[0]),t1[0].ctypes.data,t1[1].ctypes.data,z1.ctypes.data,b,len(t2[0]),t2[0].ctypes.data,t2[1].ctypes.data,z2.ctypes.data,out.ctypes.data)
 return [tuple(map(int,q[1:m+1]))for q,m in zip(out[:k],out[:k,0])]
@lru_cache(None)
def allowed(n,src):
 t=t1 if n=='A' else t2
 M,Y,G=t
 found=np.zeros(len(M),np.int32)
 for j in src:found=M[Y[j],found]
 # Restrict to images generating the corresponding factor under the shift.
 mask=np.zeros(len(M),np.int32)
 dll.generate(len(M),M.ctypes.data,Y.ctypes.data,mask.ctypes.data)
 return ((found==0)&(mask==len(M))).astype(np.uint8)
if __name__=='__main__':
 t1=loadtri('A','t');t2=loadtri('B','t')
 limit=int(sys.argv[1])
 for n,i,w,H,p in candidates():
  if (n,i)in [(7,0),(7,1)]:continue
  paths=findpaths(r0,*H,t1,t2,limit,36)
  sols=[]
  for h in paths:
   q=cr(subst(r0,h))
   if solve(q,w,0,100,1):sols.append(letter(h))
  print(n,i,p,letter(w),'maps',len(paths),','.join(map(letter,paths[:3])), 'short', sols,flush=True)
