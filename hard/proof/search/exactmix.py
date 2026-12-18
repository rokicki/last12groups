from slack import *
from fractions import Fraction as Fr
from math import gcd,lcm
def norm(row):
 g=gcd(*row.values())
 if g>1:
  for k in row:row[k]//=g
 return row
def elimination(R,n,x0):
 R=[norm(r) for r in R if r]
 Q=defaultdict(set)
 for nrow,r in enumerate(R):
  for i in r:
   if i>=0:Q[i].add(nrow)
 def key(a):
  return ((len(R[a])-1)*(min((len(Q[i]) for i in R[a] if i>=0),default=1)-1),len(R[a]))
 alive=set(range(len(R)))
 elim=[]
 while alive:
  j=min(alive,key=key)
  alive.remove(j)
  u=R[j]
  if len(u)==1 and -1 in u:raise RuntimeError('inconsistent')
  c=min((i for i in u if i>=0),key=lambda i:(len(Q[i]),abs(u[i])))
  for i in u:
   if i>=0:Q[i].remove(j)
  elim.append((c,u))
  for k in list(Q[c]):
   r=R[k];g=gcd(r[c],u[c]);v=r[c]//g;t=u[c]//g
   if t!=1:
    for i in r:r[i]*=t
   for i,w in u.items():
    if i not in r:
     if i>=0:Q[i].add(k)
     r[i]=-w*v
    else:
     r[i]-=w*v
     if r[i]==0:
      del r[i]
      if i>=0:Q[i].remove(k)
   if not r:alive.remove(k)
   else:norm(r)
  if len(elim)%200==0:print('elim',len(elim),len(alive),len(u),flush=True)
 basis=set(range(n))-set(c for c,u in elim)
 print('rank',len(elim),'free',len(basis))
 x={i:Fr(float(x0[i])).limit_denominator(1000000) for i in basis}
 x[-1]=Fr(1)
 for i,row in reversed(elim):
  x[i]=-sum((x[k]*v for k,v in row.items() if k!=i),start=Fr(0))/row[i]
 den=lcm(*(v.denominator for v in x.values()))
 return den,[int(x[i]*den) for i in range(n)]
def full(d):
 B,A,rhs,low=prepare(d);x=d['x']
 sl=rhs-A@x
 rows=[]
 for j in np.where(sl<1.e-7)[0]:
  w=A.getrow(int(j))
  r={int(i):round(6*v) for i,v in zip(w.indices,w.data)}
  assert all(abs(6*v-round(6*v))<1.e-7 for v in w.data)
  if rhs[j]:r[-1]=-round(6*rhs[j])
  rows.append(r)
 for i,v in enumerate(x):
  if abs(v)<1.e-7 and low[i]==0.:rows.append({i:1})
 rows.append({0:1,-1:-2})
 den,xx=elimination(rows,len(x),x)
 print('den',den, 'maxerr',max(abs(v/den-g) for v,g in zip(xx,x)))
 def mul(M,q):
  return [sum(round(6*v)*xx[i] for i,v in zip(M.indices[a:b],M.data[a:b])) for a,b in zip(M.indptr,M.indptr[1:])]
 cost=mul(B,xx)
 bad=[i for i,(v,g) in enumerate(zip(mul(A,xx),rhs)) if v>6*den*int(g)]
 print('failed rows',len(bad),'min',min(cost[1:4991]))
 g=gcd(*cost,6*den)
 return 6*den//g,[v//g for v in cost]
if __name__=='__main__':
 d=pickle.load(open('success21.pkl','rb'))
 den,w=full(d)
 open('cost21.txt','w').write(str(den)+'\n'+'\n'.join(map(str,w))+'\n')
