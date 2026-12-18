from qcolor12 import *
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from itertools import combinations
from math import comb
from collections import Counter
def solve(D,scale,ext=0):
 start=time.time()
 t=Test.__new__(Test);t.__dict__.update(D)
 t.price*=scale
 x=t.x*scale
 L=np.floor(x+1.e-6).astype(int);H=np.ceil(x-1.e-6).astype(int)
 assert L[0]==H[0]==scale
 n=len(x)
 if ext:
  L[1:]-=ext;H[1:]+=ext
  for i,(a,b) in enumerate(t.bounds):
   L[i]=max(L[i],int(np.ceil(a*scale-1.e-6)));H[i]=min(H[i],int(np.floor(b*scale+1.e-6)))
 N=max(H-L)
 sat=Solver(name='cd195')
 top=1+n*N
 def labels(i):return range(i+1,i+1+int(H[i]-L[i])*n,n)
 for i in range(1,n):
  a=list(labels(i))
  for u,v in zip(a,a[1:]):sat.add_clause([u,-v])
 def leq(p,m,r):
  nonlocal top
  rhs=r
  lits=[]
  for i in p:
   rhs-=L[i]
   if H[i]!=L[i]:lits.extend(labels(i))
  for i in m:
   rhs+=H[i]
   if H[i]!=L[i]:lits.extend(-k for k in labels(i))
  if rhs<0:sat.add_clause([]);return
  if rhs>=len(lits):return
  if comb(len(lits),rhs+1)<=240:
   for sub in combinations(lits,rhs+1):sat.add_clause([-j for j in sub])
  else:
   z=CardEnc.atmost(lits,bound=int(rhs),top_id=top,encoding=EncType.seqcounter)
   top=z.nv;sat.append_formula(z.clauses)
 for p,m,r in t.constraints: leq(p,m,int(round(r*scale)))
 for a,b,c,d in t.E.tolist():leq([a,b],[c,d],0)
 print('scale',scale,'n',n,'ex',ext,'aux',top,'clauses',sat.nof_clauses(),flush=True)
 while sat.solve():
  v=L.copy()
  for k in sat.get_model():
   if 0<k<=n*N and k in labels((k-1)%n):v[(k-1)%n]+=1
  assert all(v<=H)
  y=v.astype(float)
  missing=[([],s,-2*scale)for s in violations(len(t.nodes),24,4,t.closed,y,2.*scale,4)]
  missing.extend(t.exterior(y))
  print('miss',len(missing),'adj',v[1],'elapsed',round(time.time()-start,3),flush=True)
  if not missing:
   with open('qcweights'+str(scale)+'.txt','w')as f:
    print(scale,int(v[1]),file=f)
    for key,i in t.idx.items():
     if i>=2:print(*key,int(v[i]),file=f)
   sat.delete();return True
  for p,m,b in missing:leq(p,m,int(b))
 print('unsat',round(time.time()-start,3),flush=True)
 sat.delete();return False
if __name__=='__main__':
 D=pickle.load(open("qc12_2_0.5.pkl","rb"))
 for scale in sys.argv[1:]:
  if solve(D,int(scale)):break
