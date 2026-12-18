from columns import *
def prepare(d, nv=4990):
 rr=[];rhs=[]
 for typ,row in d['R']:
  if typ=='V':
   rr.append([(0,1.)]+[(i,-1.) for i in row]);rhs.append(0.)
  elif typ=='N':rr.append([(row[0],-1.)]);rhs.append(0.)
  elif typ=='F':
   rr.append([(i,1.) for i in row]);rhs.append(len(row)-2)
  else:raise ValueError()
 B=d['B'].tocsr()
 B.data=np.round(B.data*6)/6
 e=d['edge']
 cols=B.shape[1]
 base=matrix(rr,B.shape[0])
 edge=hstack([e,csr_matrix((e.shape[0],cols-e.shape[1]))])
 A=vstack([base@B,edge],format='csr')
 A.data[abs(A.data)<1.e-7]=0;A.eliminate_zeros()
 rhs=np.array(rhs+[0]*edge.shape[0])
 low=np.r_[d['lower'],np.zeros(cols-len(d['lower']))]
 return B,A,rhs,low
def solve(d,positive=True,alg='highs-ds'):
 B,A,rhs,low=prepare(d)
 # only add positivity restrictions for violated variables when steps indicate
 nv=4990
 c=np.zeros(len(low));c[0]=-1.
 ub=np.full(len(low),10.)
 low=np.maximum(low,-10)
 low[0]=1.95
 if positive:
  # V>=10*(lambda-2) selectively on previously tight cases.
  z=np.zeros(A.shape[0]);m=0
  for j,(typ,row) in enumerate(d['R']):
   if typ=='N':z[j]=10;m+=1
  A+=(csr_matrix((z,(np.arange(len(z)),np.zeros(len(z),int))),shape=A.shape))
  rhs+=z*2
  for i in range(1,nv+1):
   if d['wt'][i]<1.e-6 and ('N',(i,)) not in d['R']:d['R'].append(('N',(i,)))
  if m<sum(tp=='N' for tp,row in d['R']):return solve(d,positive,alg)
 sol=linprog(c,A,rhs,bounds=np.stack([low,ub],axis=1),method=alg,options={'primal_feasibility_tolerance':1.e-8,'dual_feasibility_tolerance':1.e-8})
 if not sol.success:print(sol.message,flush=True);quit()
 return sol,B,A,rhs,low
if __name__=='__main__':
 d=pickle.load(open('success21.pkl','rb'));q=LP(Arc(*Cs[21]),True)
 print('Nv',len(set(q.hmap.values())),flush=True)
 qt=time.time();seen=set(d['R'])
 for k in range(50):
  sol,B,A,rhs,low=solve(d,False)
  x=B@sol.x;cap=x[0]
  c=Counter()
  def add(tp,row):
   if (tp,row) in seen:return
   c[tp]+=1;d['R'].append((tp,row));seen.add((tp,row))
  for j in np.where(x[1:1+len(set(q.hmap.values()))]<-1.e-8)[0]:
   add('N',(int(j+1),))
  for M in q.F:
   bad=x[M].sum(axis=1)-(M.shape[1]-2)
   for row in M[bad>2.e-8].tolist():add('F',tuple(row))
  if not c['N']:
   for y in violations(q.N,q.b.p,q.b.minlen,q.verts,x,cap-1.e-8,5):add('V',y)
  print('step',k,'time',time.time()-qt,'cap',cap,'count',c,'min',x[1:1+len(set(q.hmap.values()))].min(),flush=True)
  d.update(wt=x,x=sol.x,y=sol.ineqlin.marginals)
  with open('slack.pkl','wb') as f:pickle.dump(d,f)
  if cap<=2+1.e-8 or not c:break
