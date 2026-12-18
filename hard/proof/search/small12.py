from itertools import product
# corner labels
turn=[0,0,-2,1,0,-2,1,0,-2,1]
pr=[3,0,1,2,6,4,5,9,7,8]
ht=[0,1,2,3,0,2,3,1,2,3]
faces=[0]*4+[1]*3+[2]*3
def before(i,F):
 return (4-(F!=0),0, [2,5,1][F],0,1,4+(F==1),0,1-(F==1),[1,4,0][F],0)[i]
def after(i,F):
 return (0,2+(F!=0),0,[4,1,5][F],0,0,1-(F==1),0,F==1,[4,1,5][F])[i]
def end(i,j):
 return after(i,faces[j])+after(j,faces[i])
def start(i,j):
 return before(pr[i],faces[j])+before(pr[j],faces[i])
def can(i,j):
 return ht[i]!=ht[j] and (i in (5,7))==(j in (5,7))
def allcost():
 for i in range(10):print(i, ' '.join(f'{start(i,j)}{end(i,j)}' if can(i,j) else '--' for j in range(10)))
 import numpy as np
 T=np.full((2,10,10),99,dtype=int)
 for i,j in product(range(10),repeat=2):
  if can(i,j):T[0,i,j]=end(i,j);T[1,pr[i],pr[j]]=start(i,j)
 W=np.full((10,6,10),10000,dtype=int)
 for i in range(10): W[i,0,i]=0
 for n in range(1,25):
  W=np.array([np.roll((W+T[(n-1)%2,:,j]).min(axis=-1),turn[j]*(-1)**n,axis=1) for j in range(10)]).transpose(1,2,0)
  print(n, W.min(), W[:,0,:].diagonal().min(),W[:,:, :].min(axis=(0,2)))
if __name__=='__main__':allcost()
