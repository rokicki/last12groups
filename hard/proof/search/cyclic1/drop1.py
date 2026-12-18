from words1 import *
def red(w):return min((v[i:]+v[:i]for v in (cr(w),inv(cr(w)))for i in range(len(v))),default=())
R=[(i,(i+3)%6,i,~((i+4)%6),~((i+1)%6)) for i in range(6)]
def plug(w,x,v):
 return cr(sum((v if i==x else inv(v) if i==~x else(i,)for i in w),()))
def drop(k,t):
 omit=2*k
 reps={(omit+i)%6:tuple(~((omit+j+i)%6) for j in (4,2))for i in [0,t]}
 rr=[]
 for j in range(6):
  if j not in [0,t]:rr.append(R[j])
 for x,v in reps.items():
  rr=[plug(w,x,v) for w in rr]
 return rr
if __name__=='__main__':
 for t in [1,3,5]:
  for i in range(3):
   print(t,i,drop(i,t))
