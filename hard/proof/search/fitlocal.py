from mixrim import *
def fit():
 Arc,L,R,t,m,old,new,w=getmodel()
 start=now();tab={};lb=[];ub=[];base=[]
 def var(kind,k):
  if kind=='P':i=(kind,k);g=w['x'][w['tab'][i]]
  else:
   a,l,i,b=k
   if m not in k and t not in k:return -1
   if m in k:
    if t in k:k=new[kind,k]
    elif kind=='V':k=(~b,~i,~l,~a)
    else:k=(~b,~nxt[l],~prev[i],~a)
   i=(kind,k);g=old.get(i,None)
  if i not in tab:
   tab[i]=len(tab)
   lb.append(0. if kind=='V' else -5.);ub.append(2. if kind=='V' else 5.)
   base.append(g)
  return tab[i]
 idx={o:var(*o) for o in list(old)+list(new)}
 V=[k for v,k in idx if v=='V']
 nodes=sorted({(a,l,i) for a,l,i,b in V},key=lambda z:m not in z)
 ii={u:k for k,u in enumerate(nodes)}
 verts=np.array([(ii[a,l,i],ii[l,i,b],turn[i],k) for k,(a,l,i,b) in enumerate(V)],np.int32)
 cuts={}
 def add(kind,args,bound):
  v=defaultdict(int)
  for o,s in args:
   if o[0]=='P':v[var(*o)]+=s
   elif idx[o]<0:bound-=s*old[o]
   else:v[idx[o]]+=s
  if not v:
   assert bound>=-1e-7,(kind,args,bound)
  else:
   k=tuple(sorted(v.items()))
   if k not in cuts or cuts[k]>bound:cuts[k]=bound
 for i in Arc:
  for l in L[i]:
   j,r=prev[i],nxt[l]
   if (l,i)>(j,r):continue
   for a,b,c,d in product(L[l],R[i],L[j],R[r]):
    if t not in (l,i,a,b,c,d):continue
    add('E',[(('V',(a,l,i,b)),1),(('V',(c,j,r,d)),1),(('F',(c,l,i,b)),-1),(('F',(a,j,r,d)),-1)],0)
 print('E constraints',len(cuts),flush=True)
 for f in faces:
  for ng in product(*(L[i] for i in f)):
   if t in ng:add('F',[(('F',(ng[k-1],ng[k],i,nxt[ng[(k+1)%len(f)]])),1) for k,i in enumerate(f)],len(f)-2)
 for c,l,a in product(L[t],repeat=3):
  add('P',[(('F',(c,l,t,nxt[a])),1),(('P',(l,a)),-1),(('P',(c,l)),1)],59/60)
 print('constraints',len(cuts),'vars',len(tab), flush=True)
 oldverts={j:o for o,j in w['tab'].items() if o[0]=='V'}
 for y in w['cycs']:
  add('V',[(oldverts[k],-1) for k in y],-2.)
 n=len(tab)
 x0=np.asarray([g if g is not None else 0. for g in base])
 free=np.array([g is None for g in base]);z0=set(np.where(free)[0])
 for j in range(150):
  I=[];J=[];X=[]
  for i,k in enumerate(cuts):
   for g,t0 in k:I.append(i);J.append(g);X.append(t0)
  A=sp.coo_matrix((X,(I,J)),shape=(len(cuts),n)).tocsr()
  rhs=np.asarray(list(cuts.values()))
  dd=rhs-A@x0
  for k in np.where(dd<-1.e-7)[0]:
   if not np.any(free[A.indices[A.indptr[k]:A.indptr[k+1]]]):
    free[A.indices[A.indptr[k]:A.indptr[k+1]]]=True
  while True:
   L=A[:,free].tocsr()
   rows=np.where(np.diff(L.indptr)>0)[0];L=L[rows];v=dd[rows]
   size=L.shape[1];bold=~np.isin(np.where(free)[0],list(z0))
   ABS=sp.vstack([sp.eye(size),-sp.eye(size)],format='csr')
   C=sp.vstack([sp.hstack([L,sp.csr_matrix(L.shape)]),sp.hstack([ABS,-abs(ABS)])],format='csr')
   aug=sp.hstack([C,sp.csr_matrix(np.r_[np.full(len(v),-1.),np.zeros(2*size)][:,None])],format='csr')
   bounds=np.vstack([np.stack([np.array(lb)[free]-x0[free],np.array(ub)[free]-x0[free]],axis=1),np.tile([0.,10.],(size+1,1))])
   sol=linprog(np.r_[np.zeros(size),bold*1.,1e6],aug,np.r_[v,np.zeros(2*size)],bounds=bounds,method='highs-ds',options={'primal_feasibility_tolerance':1e-8,'dual_feasibility_tolerance':1e-8})
   if not sol.success:print(sol.message);return
   print('LP',size,len(v),'penalty',sol.x[-1], 'time',round(now()-start,2),flush=True)
   if sol.x[-1]<1e-8:break
   dual=A[rows].T@sol.ineqlin.marginals[:len(v)]
   active=(abs(dual)>1.e-6)&(~free)
   if not any(active):print('infeasible');return
   free[active]=True
  xx=x0.copy();xx[free]+=sol.x[:size]
  sol.x=xx
  allv=dict(old);allv.update({k:sol.x[i] for k,i in idx.items() if i>=0})
  weights=np.array([allv['V',k] for k in V])
  bad=list(violations(len(nodes),4,3,verts,weights,2.,5))
  print('step',j,len(cuts),'bad',len(bad),'cost',sol.fun,'time',round(now()-start,2),flush=True)
  for y in bad:add('V',[(('V',V[i]),-1) for i in y],-2.)
  if not bad:
   print('FOUND')
   pickle.dump({k:sol.x[i] for k,i in tab.items()},open('free21local.pkl','wb'));return
if __name__=='__main__':fit()
