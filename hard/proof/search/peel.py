from collections import deque
import sys,time
order=6
def red(w):
 a=[]
 for i in w:
  if i==0:continue
  if abs(i)==9:
   if a and a[-1]==-i:a.pop()
   else:a.append(i)
  else:
   if a and abs(a[-1])!=9:i+=a.pop()
   i%=order
   if i:a.append(i)
 return tuple(a)
def inv(w):return tuple(-x if abs(x)==9 else -x%order for x in reversed(w))
def normalize(w):
 w=red(w)
 while len(w)>1 and (abs(w[0])!=9 and abs(w[-1])!=9 or w[0]==-w[-1]):
  w=red(w[1:]+w[:1])
 if len(w)<2:return w
 return min(v[j:]+v[:j] for v in (w,inv(w)) for j,x in enumerate(v) if abs(x)==9)
def parse(z):return red({'t':1,'x':9,'T':-1,'X':-9}[i] for i in z)
def out(w):return ''.join('x' if q==9 else 'X' if q==-9 else 't'*q if 2*q<=order else 'T'*(order-q) for q in w)
def length(w):return sum(1 for z in w if abs(z)==9)
def rules(r):
 d={9:[],-9:[]}
 for v in [r,inv(r)]:
  for j,x in enumerate(v):
   if abs(x)==9:d[x].append(inv(v[j+1:]+v[:j]))
 return d
def change(w,d):
 for i,x in enumerate(w):
  if abs(x)==9:
   for r in d[x]:
    yield normalize(w[:i]+r+w[i+1:]),(i,out(r))
def bfs(s,d,cap,maxN=2*10**5):
 start=normalize(s)
 qu=deque([start])
 ptr={start:None}
 while qu:
  w=qu.popleft()
  if not w:
   trace=[]
   while ptr[w] is not None:
    w,path=ptr[w]
    trace.append((out(w),path))
   return trace[::-1]
  for z,path in change(w,d):
   if length(z)>cap or z in ptr:continue
   ptr[z]=(w,path);qu.append(z)
  if len(ptr)>maxN:return f'overflow {len(ptr)}'
 return f'no {len(ptr)}'
r=parse("xxxttXt")
g=parse('xTXTTxttXttX')
if __name__=='__main__':
 d=rules(r)
 for w in [g*2+(1,),g+(1,)+inv(g)+(-1,)]:
  print(out(normalize(w)),length(normalize(w)))
  for m in range(length(normalize(w)),20,2):
   a=bfs(w,d,m);print(m,a,flush=True)
   if type(a)==list:break
