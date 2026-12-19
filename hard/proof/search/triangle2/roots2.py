from itertools import product
def inv(w):return tuple(-i for i in w[::-1])
def red(w,cyc=False):
 r=[]
 for i in w:
  if r and abs(r[-1])%10==abs(i)%10:
   j=r.pop()
   e=((abs(j)//10+1)*(1 if j>0 else -1)+(abs(i)//10+1)*(1 if i>0 else -1)+2)%6-2
   if e:r.append((1 if e>=0 else -1)*(abs(i)%10+10*(abs(e)-1)))
  else:r.append(i)
 if cyc:
  while len(r)>1 and abs(r[0])%10==abs(r[-1])%10:
   r=list(red(r[1:]+r[:1]))
 return tuple(r)
def canon(w):
 w=red(w,True)
 return min((u[i:]+u[:i] for u in (w,inv(w)) for i in range(len(u))),default=())
def out(w):return ''.join(('abcde' if i>0 else 'ABCDE')[abs(i)%10-1]+('^2' if abs(i)//10==1 else '^3' if abs(i)//10==2 else '') for i in w)
a,b,c,d=[(i+11,) for i in range(4)]
def getrels(L):
 a,b,c,d=[red(p*2) for p in L]
 T=a+b+a
 U=L+[red(T+u+inv(T)) for u in L[:2]]
 return [canon(red(U[i+1]*2+U[i+2]+U[i+1]*2+inv(U[i]*2))) for i in range(4)]
def twist(L,i,j,k):
 def exp(u):return u*k if k>=0 else inv(u)*-k
 return [u if n!=i else red(exp(L[j])+u+inv(exp(L[j]))) for n,u in enumerate(L)]
LL=[(1,),(2,),(3,),(4,)]
if __name__=='__main__':
 R0=getrels(LL)
 print([out(z) for z in R0],list(map(len,R0)))
def forms(w):
 for s in (w,inv(w)):
  for i in range(len(s)):
   yield s[i:]+s[:i]
def combo(a,b):
 return sorted({canon(u+v) for u in forms(a) for v in forms(b) if abs(u[-1])%10==abs(v[0])%10},key=lambda t:(len(t),t))
def test():
 for i,x in enumerate(R0):
  for j,y in enumerate(R0[:i+1]):
   V=[a for a in combo(x,y) if a]
   print(i,j,[(len(v),out(v)) for v in V[:3]])
if __name__=='__main__':test()
