"""Prove the fourth relator in E,F,G by three applications of the cyclic relations."""
from collections import deque
def inv(w):return w[::-1].swapcase()
def cyclic(w):
 a=[]
 for i in w:
  if a and i.swapcase()==a[-1]:a.pop()
  else:a.append(i)
 while a and a[0].swapcase()==a[-1]:
  a.pop();a.pop(0)
 return ''.join(a)
def forms(w):
 for u in (w,inv(w)):
  for i in range(len(w)):
   yield u[i:]+u[:i]
def cycle(w):return w.translate(str.maketrans('efgEFG','fgeFGE'))
def getrules():
 r='eeeFGfG'
 for j in range(3):
  for v in forms(r):
   for i in range(1,8):
    yield v[:i],inv(v[i:])
  r=cycle(r)
def prove(limit):
 rule=list(getrules())
 start='gFFeGGfEE'
 q=deque([(start,[])])
 seen={min(forms(start))}
 while q:
  w,p=q.popleft()
  if w in (v for v,t in rule if len(v)==7):
   return p+[(w,w,'','')]
  for v in forms(w):
   for h,t in rule:
    if not v.startswith(h) or len(v)-len(h)+len(t)>limit:continue
    a=cyclic(t+v[len(h):])
    if not a:return p+[(v,h,t,a)]
    b=min(forms(a))
    if b not in seen:
     q.append((a,p+[(v,h,t,a)]));seen.add(b)
 raise ValueError('inconclusive')
if __name__=='__main__':
 path=prove(10);print(*path,sep='\n')
 w='gFFeGGfEE'
 for v,h,t,a in path:
  assert v in forms(w) and v.startswith(h) and (h,t) in getrules()
  w=cyclic(t+v[len(h):])
  assert w==a
 assert w==''
 print('PASS')
