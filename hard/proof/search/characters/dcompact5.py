from eliminate5 import *
from trip5 import choose
def record(w):
 print('start',string(w))
 while True:
  b,w=minw(w,3)
  print('basis',string(b),':',string(w))
  v=min((s for j in range(len(w)) for s in mul(w,j)),key=count,default=None)
  if v is None or count(v)==count(w):return w
  w=v
  print('multiply',string(w))
W=record(choose((3,8,11))[0])
with open('char5_c.txt','w')as f:
 print(3,file=f)
 for w in W:print(*w,file=f)
