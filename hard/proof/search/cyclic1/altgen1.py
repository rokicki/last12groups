from itertools import product
def tag(t):return t if t>=0 else ~t
def cyc(w):
 a=[]
 for v in (w,tuple(~x for x in w[::-1])):
  for b in (1,-1):
   for i in range(len(v)):
    z=v[i:]+v[:i]
    for g in range(6):
     a.append(tuple((1 if y>=0 else -1,(b*(tag(z[(k+1)%len(z)])-tag(y))+g*((y>=0)-(z[(k+1)%len(z)]<0)))%6)for k,y in enumerate(z)))
 return min(a)
def rel(w):
 def av(k):return 'a'*k if k<=3 else 'A'*(6-k)
 return ''.join(('b' if x==1 else 'B')+av(r)for x,r in w)
def records(n):
 for t in open('hits1_'+str(n)+'.txt'):
  w=list(map(int,t.split()))
  yield tuple(w[:n]),tuple(w[n:])
if __name__=='__main__':
 import math
 from collections import Counter
 for n in (5,7,9):
  gen={}
  for i,(w,state) in enumerate(records(n)):
   v=cyc(w)
   gen.setdefault(v,[]).append((i,w,state))
  print('len',n,len(gen),'short',sum(any(k[2][-1]==k[2][-2]for k in b) for b in gen.values()))
  if n>7:continue
  from arc import Arc
  for v,jobs in gen.items():
   b=Arc(6,rel(v));l=Counter(map(len,b.F))
   print('ids',','.join(str(i)for i,w,j in jobs),'rel',rel(v),'wgt',b.d,'face',len(b.F),min(l),'lift',*[j[-1]for i,w,j in jobs if j[-2]==j[-1]])
