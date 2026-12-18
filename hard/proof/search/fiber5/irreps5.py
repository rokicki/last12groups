import numpy as np
from itertools import product,combinations
from collections import Counter
from k5data import rels,comm

def factor(B):
 mat=np.array(B,dtype=int)%3
 terms=[];used=set()
 while np.any(mat):
  i,j=np.argwhere(mat)[0];used.add(i);used.add(j)
  p=mat[:,j]*mat[i,j]%3
  q=mat[i,:]
  terms.append((p,q))
  mat=(mat-np.outer(p,q)+np.outer(q,p))%3
 return np.array(terms,dtype=int).reshape((-1,2,6)),[k for k in range(6) if k not in used]
def central():
 for v in product(range(3),repeat=6):
  if any(v) and v>tuple(-i%3 for i in v): continue
  B=np.zeros((6,6),int)
  for (i,j),w in zip(combinations(range(6),2),np.array(comm)@v):B[i,j]=w;B[j,i]=-w
  terms,rad=factor(B)
  # Verify both the form and the complementary coordinates over F_3.
  check=sum((np.outer(x,y)-np.outer(y,x) for x,y in terms),np.zeros_like(B))
  assert np.all((check-B)%3==0)
  matrix=np.vstack([terms.reshape(-1,6),np.eye(6,dtype=int)[rad]])
  assert matrix.shape==(6,6)
  for i in range(6):
   j=next(j for j in range(i,6) if matrix[j,i]%3!=0)
   matrix[[i,j]]=matrix[[j,i]]
   matrix[i]=matrix[i]*matrix[i,i]%3
   matrix[i+1:]=(matrix[i+1:]-np.outer(matrix[i+1:,i],matrix[i]))%3
  yield v,terms,rad
def reps(abelian=True):
 for v,t,rad in central():
  if not any(v) and not abelian:continue
  for l in product(range(3),repeat=len(rad)):
   if not any(v) and (not any(l) or l>tuple(-i%3 for i in l)):continue
   z=[0]*6
   for j,s in zip(rad,l):z[j]=s
   yield v,t,np.array(z)
def find(v,t,z):
 dim=len(t);d=3**dim
 pts=np.asarray(list(product(range(3),repeat=dim)),dtype=int).reshape((d,dim))
 base=3**np.arange(dim)[::-1];ident=np.arange(d)
 acts={}
 for j in range(6):
  p=t[:,0,j];q=t[:,1,j]
  perm=((pts+p)%3)@base
  power=(pts@q+z[j])%3
  acts[j+1]=(perm,power);act=np.argsort(perm)
  acts[-j-1]=(act,(-power[act])%3)
 A=np.zeros((len(rels),d,6,d,3),dtype=np.int16)
 for k,w in enumerate(rels):
  per=ident;exp=np.zeros(d,int)
  for i in w:
   a,b=acts[i]
   if i>0:A[k,ident,i-1,per,exp]+=1
   exp=(exp+b[per])%3;per=a[per]
   if i<0:A[k,ident,-i-1,per,exp]-=1
  assert np.all(per==ident) and np.all(exp==0),(v,z,k)
 A=A.reshape((-1,d*6,3))
 return A[:,:,:2]-A[:,:,2,None]
if __name__=='__main__':
 print('central chars',Counter(len(t) for v,t,r in central()))
 print('irreps',Counter(len(t)for v,t,r in reps()))
 for v,t,z in reps(False):
  if any(z):continue
  A=find(v,t,z)
 print('OK')
