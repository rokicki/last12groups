from words1 import *
from collections import defaultdict,Counter
import pickle
def paths(s,h):
 a,b=s
 ind={};sl={}
 AA=A[0];BB=B[0];L1=A[1][:,a];L2=B[1][:,b]
 u,v=np.zeros(1,int),np.zeros(1,int)
 w=np.zeros((1,h),np.int8)
 for d in range(h+1):
  ix=defaultdict(list)
  for i,z in enumerate(u.astype(np.int64)*len(B[0])+v):
   ix[int(z)].append(i)
  yield ix,w
  if d==h:break
  aa=[];bb=[];t=[]
  for i in range(-6,6):
   mask=w[:,d-1]!=~i if d else [True]
   aa.append(AA[L1[i],u[mask]]);bb.append(BB[L2[i],v[mask]])
   x=w[mask].copy();x[:,d]=i;t.append(x)
  u=np.concatenate(aa);v=np.concatenate(bb);w=np.concatenate(t)
def val(c):return c if c>=0 else ~c
def canon(w):
 return min(v for u in [w,inv(w)]for j in range(len(w))if u[j]>=0 for v in [shift(u[j:]+u[:j],-u[j])])
def getrels(s,h):
 old=None
 for d,(ix,ww) in enumerate(paths(s,h)):
  if not d:old=(ix,ww);continue
  for parity,(iy,w2) in enumerate([old,(ix,ww)]):
   k=d-1+parity; ans=set()
   for z,ids in ix.items():
    if len(ids)==1 and (not parity and z not in iy or parity):continue
    for i in ids:
     if ww[i,0]!=0:continue
     u=tuple(map(int,ww[i,:d]))
     for j in iy.get(z,[]):
      if k and (w2[j,0]==0 or w2[j,k-1]==ww[i,d-1]):continue
      v=u+inv(tuple(map(int,w2[j,:k])))
      if canon(v)==v:ans.add(v)
   yield d+k,sorted(ans)
  old=ix,ww
if __name__=='__main__':
 import sys
 for mode in sys.argv[1:]:
  s=(1,1) if mode=='s' else (11,11)
  data={}
  for n,L in getrels(s,5):
   print(mode,n,len(L),[v for v in L[:4]],flush=True);data[n]=L
  pickle.dump(data,open('short'+mode+'.pkl','wb'))
