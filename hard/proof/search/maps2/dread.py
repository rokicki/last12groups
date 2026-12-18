from collections import Counter
import sys
def word(a):
 out=[]
 for i in a:
  if out and out[-1]==-i:out.pop()
  else:out.append(i)
 return tuple(out)
def cyclic(u):
 a=0;b=len(u)
 while a+1<b and u[a]==-u[b-1]:a+=1;b-=1
 return u[a:b]
def inv(w):return tuple(-i for i in reversed(w))
def file(k):
 with open('dsl2_'+str(k)+'.txt') as f:
  q,m=map(int,f.readline().split());assert q==k
  rows=[tuple(map(int,s.split())) for s in f]
  assert len(rows)==m+228,(len(rows),m)
  return rows[:m-q],rows[m-q:]
def get(k):
 sec,r=file(k)
 z=[0]+[1]*k
 for i,w in enumerate(sec):
  assert max(map(abs,w))==max(map(abs,w))<len(z),(i,w)
  z.append(sum(z[abs(j)] for j in w))
 return sec,r,z
def expand(k,cap=50000):
 S,R,Z=get(k)
 H={0:()}
 for i in range(1,k+1):H[i]=H[-i]=(i,)
 def ex(w):
  out=[]
  for j in w:
   for i in H[j]:
    if out and out[-1]==i:out.pop()
    else:out.append(i)
  return tuple(out)
 for j,w in enumerate(S,k+1):
  if all(x in H for x in w):
   q=ex(w)
   if len(q)<=cap:H[j]=q;H[-j]=q[::-1]
 v=[]
 for w in R:
  if all(x in H for x in w):
   q=ex(w)
   i=0;j=len(q)
   while i+1<j and q[i]==q[j-1]:i+=1;j-=1
   if j>i:v.append(q[i:j])
 return sorted(set(v),key=lambda x:(len(x),x))
if __name__=='__main__':
 for k in map(int,sys.argv[1:]):
  S,R,Z=get(k)
  print(k,'sec',len(S),'max',max(Z),'norm',sum(Z[abs(i)]for w in R for i in w),'len',sum(map(len,R)),flush=True)
  v=expand(k)
  print('expanded',len(v),[(len(q),''.join(map(str,q[:27])))for q in v[:10]])
