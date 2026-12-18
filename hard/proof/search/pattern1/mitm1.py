from target1 import *
import time
def reach(seed, depth):
 v={tuple(seed):''}
 f=[tuple(seed)]
 for i in range(depth):
  u=[]
  for state in f:
   w=v[state]
   for l,m in zip('aAbB',actions):
    s=tuple(m[j]for j in state)
    if s not in v:
     v[s]=w+l
     u.append(s)
  yield i+1,u,v
  f=u
def search(title,f,depth=13,back=8):
 for n,layer,T in reach(base,depth):
  print('level',n,len(T))
 def match(t):
  s=tuple(t)
  if s in T:return T[s]
  for r,w,V in reach(s,back):
   for a in w:
    if a in T:return T[a]+V[a][::-1].swapcase()
  return '.'
 for target in f:
  print(title,match(target),flush=True)
if __name__=='__main__':
 search('plus',plus+cent)
