from drop1 import *
from piece1 import Piece
import sys
class Words:
 def __init__(self,rels):
  self.rels=rels
  self.m=m=max(map(len,rels))
  self.C=[]
  self.base=[]
  self.nx=nx={};self.b=b={}
  for w in rels:
   n=len(self.C)//2
   f=tuple(range(n,n+len(w)));self.base.append(f)
   for i,j,c,d in zip(f,f[1:]+f[:1],w,w[1:]+w[:1]):
    self.C.extend((i,~i));nx[i]=j;nx[~j]=~i;b[i]=c;b[~i]=~d
  self.pr={j:i for i,j in nx.items()}
  self.v={i:0 for i in self.C}
  self.pre={i:[l for l in self.C if b[nx[l]]==~b[i] and l!=~i] for i in self.C}
 def __str__(self):
  return ','.join(''.join((chr(97+c)if c>=0 else chr(65+~c))for c in w)for w in self.rels)
def drop2(t,i,j):
 reps={o:tuple(~((o+n)%6) for n in (4,2))for o in [2*i,(t+2*j)%6]}
 W=[r for k,r in enumerate(R) if k not in [0,t]]
 for x,v in reps.items():W=[plug(w,x,v) for w in W]
 return W
if __name__=='__main__':
 for title in sys.argv[1:]:
  try:
   q=Piece(1,Words(drop2(*map(int,title))));q.solve(title)
  except OverflowError:print('limit',title,flush=True)
