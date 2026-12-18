from minrel import *
from heapq import heappush,heappop
def proof(w,R,slack,limit):
 mat=defaultdict(list)
 for j,r in enumerate(R):
  for a in sym(r):
   for i in range(1,len(a)+1):
    mat[a[:i]].append((inv(a[i:]),j,a))
 w=canonical(w)
 todo=[(0,len(w),w)]
 done={w:None};length={w:0}
 longest=max(map(len,R))
 while todo and len(done)<limit:
  n,k,u=heappop(todo)
  for i in range(k):
   v=rot(u,i)
   for j in range(min(k,longest),0,-1):
    for z,b,a in mat.get(v[:j],()):
     if k-j+len(z)>len(w)+slack+2:continue
     part=z+v[j:]
     g=canonical(part)
     if len(g)>len(w)+slack or g in done:continue
     done[g]=(u,v,j,z,b,a)
     if not g:
      ans=[]
      while done[g]:
       u,v,j,z,b,a=done[g]
       ans.append((show(v),show(v[:j]),show(z),b,show(a),show(g)))
       g=u
      return ans[::-1]
     heappush(todo,(n+1,len(g),g))
if __name__=='__main__':
 r=word('aaaBCbC');s=word('CABaCaaba')
 for a,b in [(s,r),(r,s)]:
  print(proof(a,[shift(b,j,3)for j in range(3)],9,40000))
