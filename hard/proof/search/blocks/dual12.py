import pickle
from fractions import Fraction
from itertools import *
D=pickle.load(open('qs12_0.5.pkl','rb'))
R={v:k for k,v in D['idx'].items()}
nx={0:1,1:2,2:3,3:0,4:5,5:6,6:4,7:8,8:9,9:7,10:10}
pr={j:i for i,j in nx.items()}
def flip(t,i,j,a,b):
 return t,j,i,b,a
def rev(t):return tuple((i if i!=10 else 10) for i in t)
def path(ps,edge):
 if not edge:
  if ps[-1][2]==10 or join(ps[-1],ps[0]):return ps
  return
 for i,e in enumerate(edge):
  for f in [e,flip(*e)]:
   if not ps:
    if any(10==a[1] or 10==a[2] for a in edge) and f[1]!=10:continue
   elif not join(ps[-1],f):continue
   a=path(ps+[f],edge[:i]+edge[i+1:])
   if a:return a
def join(e,f):
 t,i,j,a,b=e
 return (f[0]==1-t and f[2]==b and f[3]==i and (nx if t else pr)[j]==f[1] and j!=10)
for (a,b,t),v in zip(D['constraints'],D['dual']):
 if abs(v)<1e-7 or t>=0: continue
 q=path([],[R[e][1:] for e in b if e>=2])
 if q:
  print('boundary' if a else 'vertex',Fraction(-v).limit_denominator(1000),*[('IT'[z],i,j) for z,i,j,aa,bb in q])
 else:print('err')
