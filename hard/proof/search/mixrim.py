from ex21 import *
from scipy.optimize import linprog
from time import time as now
import pickle
def getmodel(orig='out0'):
 w=pickle.load(open(orig+'.pkl','rb'))
 T=w['tab'];x=w['x']
 Arc,L,R,t=prepare(0)
 m=~t
 Arc.append(m);nxt[m]=prev[m]=m;turn[m]=1
 L[m]=[~i for i in R[t]]
 for i in L[t]:L[~i].append(m)
 R={i:[j for j in Arc if i in L[j]] for i in Arc}
 def mirror(kind,k):
  a,l,i,b=k
  return (~b,~i,~l,~a) if kind=='V' else (~b,~nxt[l],~prev[i],~a)
 old={};new={}
 for l in Arc:
  for i in R[l]:
   j=prev[i]
   for kind in ['V','F']:
    for a,b in product(L[l if kind=='V' else j],R[i]):
     k=a,l,i,b
     c=mirror(kind,k)
     if m not in k:old[kind,k]=x[T[kind,k]]
     elif t not in k:old[kind,k]=x[T[kind,c]]
     else:new[kind,k]=min(k,c)
 print('old',len(old),'new',len(new),'free',len(set(new.values())),flush=True)
 return Arc,L,R,t,m,old,new,w
def tryfit():
 Arc,L,R,t,m,old,new,w=getmodel()
 start=now()
 tab={v:i for i,v in enumerate(sorted({(u,k) for (u,_),k in new.items()}))}
 n=len(tab);low=[0 if k[0]=='V' else -5. for k in tab];high=[3. for _ in tab]
 number={o:tab[o[0],u] for o,u in new.items()}
 cuts={};fails=Counter()
 def add(kind,args,bound):
  v=defaultdict(int)
  for o,s in args:
   if o in old:bound-=s*old[o]
   else:v[number[o]]+=s
  if not v:
   if bound<-1e-7:fails[kind]+=1
  else:
   k=tuple(sorted(v.items()))
   if k not in cuts or cuts[k]>bound:cuts[k]=bound
 for i in Arc:
  for l in L[i]:
   j,r=prev[i],nxt[l]
   if (l,i)>(j,r):continue
   for a,b,c,d in product(L[l],R[i],L[j],R[r]):
    if t not in (l,i,a,b,c,d) or m not in (l,i,a,b,c,d):continue
    add('E',[(('V',(a,l,i,b)),1),(('V',(c,j,r,d)),1),(('F',(c,l,i,b)),-1),(('F',(a,j,r,d)),-1)],0)
 for f in faces:
  for ng in product(*(L[i] for i in f)):
   if t in ng and m in ng:add('F',[(('F',(ng[k-1],ng[k],i,nxt[ng[(k+1)%len(f)]])),1) for k,i in enumerate(f)],len(f)-2)
 print('cuts',len(cuts),'fail',fails,flush=True)
 if fails:return
 V=[k for v,k in new if v=='V']+[k for v,k in old if v=='V']
 nodes=sorted({(a,l,i) for a,l,i,b in V},key=lambda v:m not in v)
 idx={u:k for k,u in enumerate(nodes)}
 verts=np.array([(idx[a,l,i],idx[l,i,b],turn[i],k) for k,(a,l,i,b) in enumerate(V)],np.int32)
 for j in range(100):
  I=[];J=[];X=[]
  for i,k in enumerate(cuts):
   for g,t0 in k:I.append(i);J.append(g);X.append(t0)
  A=sp.coo_matrix((X,(I,J)),shape=(len(cuts),n)).tocsr()
  sol=linprog([0.]*n,A,list(cuts.values()),bounds=list(zip(low,high)),method='highs-ds')
  if not sol.success:
   print(sol.message);return
  allv=dict(old);allv.update({k:sol.x[i] for k,i in number.items()})
  weights=np.array([allv['V',k] for k in V])
  bad=list(violations(len(nodes),4,3,verts,weights,2.,5))
  print('step',j,len(cuts),'bad',len(bad),round(now()-start,2),flush=True)
  for y in bad:add('V',[(('V',V[i]),-1) for i in y],-2.)
  if fails:print('fails',fails);return
  if not bad:
   print('FOUND')
   pickle.dump({k:sol.x[i] for k,i in number.items()},open('mixedrim.pkl','wb'));return
if __name__=='__main__':tryfit()
