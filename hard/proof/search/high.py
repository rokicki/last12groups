from arc import *
from merge import Merge
import ctypes as ct
import sys,time,pickle,random
from scipy.optimize._highspy._core import _Highs,HighsStatus
from collections import Counter
from pathlib import Path
fn=ct.CDLL('./cyc.so').viol
I=ct.c_int;D=ct.c_double;V=ct.c_void_p
fn.argtypes=[I,I,I,I,V,V,D,I,I,V,V,I,I];fn.restype=I
maxR=15000;maxL=maxR*100
Out=np.zeros(maxL,np.int32);Off=np.zeros(maxR+1,np.int32)
def violations(N,P,L,E,w,cap=2.,cover=1,col=1):
 assert E.dtype==np.int32 and E.flags.c_contiguous and w.dtype==np.double and w.flags.c_contiguous
 k=fn(N,P,L,len(E),E.ctypes.data,w.ctypes.data,cap-1e-7,cover,col,Out.ctypes.data,Off.ctypes.data,maxL,maxR)
 if k<0:raise ValueError()
 for j in range(k):yield tuple(Out[Off[j]:Off[j+1]].tolist())
class LP:
 def __init__(self,base,quad=False,dim='full'):
  self.b=base;self.quad=quad
  self.start=time.time()
  self.n=1;self.u=0;self.tab={};self.fl={};self.hmap={};self.verts=[];self.infs=[];self.ns=dim
  def var(q):
   if q not in self.tab:self.tab[q]=self.n;self.n+=1
   return self.tab[q]
  pr=base.pr;nx=base.nx
  # vertex weights for consecutive corner types a,l,i,b
  if quad:
   verts={}
   for a,l,i in base.T:
    verts[a,l,i]=len(verts)
   for a,l,i in base.T:
    for b in base.post[i]:
     k=var(('V',min((a,l,i,b),(~b,~i,~l,~a))))
     self.verts.append((verts[a,l,i],verts[l,i,b],base.v[i]%base.p,k))
     self.hmap[a,l,i,b]=k
   self.N=len(verts)
   for l,i in base.nodes:
    for c,b in it.product(base.pre[pr[i]],base.post[i]):
     k=var(('F',min((c,l,i,b),(~b,~nx[l],~pr[i],~c))))
     self.fl[c,l,i,b]=k
   e=[]
   for l,i in base.nodes:
    j,r=pr[i],nx[l]
    if (l,i)!=min((l,i),(j,r),(~i,~l),(~r,~j)):continue
    for a,b,c,d in it.product(base.pre[l],base.post[i],base.pre[j],base.post[r]):
     e.append((self.hmap[a,l,i,b],self.hmap[c,j,r,d],self.fl[c,l,i,b],self.fl[a,j,r,d]))
   self.pairs=np.array(e,dtype=np.int32)
   self.pok=np.ones(len(e),dtype=bool)
  else:
   self.verts=[(a,b,v,k+1) for a,b,v,k in base.edges];self.N=len(base.nodes);self.n+=base.d
  self.verts=np.array(self.verts,dtype=np.int32)
  self.F=[]
  for f in base.F:
   M=[]
   for nbr in it.product(*[base.pre[i] for i in f]):
    if quad:
     row=[self.fl[nbr[j-2],nbr[j-1],f[j-1],nx[nbr[j]]] for j in range(len(f))]
    else:
     row=[base.T[nbr[j-1],f[j-1],nx[nbr[j]]]+1 for j in range(len(f))]
    M.append(row)
   self.F.append(np.array(M,dtype=np.int32))
  self.Fok=[np.ones(len(A),dtype=bool) for A in self.F]
  self.seen=set(); self.data=[]
  self.high=_Highs();h=self.high
  for k,v in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex'),('simplex_strategy',1)]:h.setOptionValue(k,v)
  n=self.n
  res=h.addCols(n,np.array([-1.]+[0.]*(n-1)),np.zeros(n),np.ones(n)*2,0,np.zeros(n,dtype=np.int32),np.zeros(0,dtype=np.int32),np.zeros(0))
  assert res==HighsStatus.kOk
  print('LP n',self.n,'f',list(map(len,self.F)),'edges',len(self.verts),'pairs',len(self.pairs) if quad else None,flush=True)
 def add(self,data):
  if not data:return
  rhs=[];rows=[];cols=[];vals=[]
  for typ,x in data:
   j=len(rhs)
   if typ=='F':rhs.append(len(x)-2.)
   elif typ=='V':rhs.append(0.); rows.append(j);cols.append(0);vals.append(1.)
   else:rhs.append(0.)
   for i,v in enumerate(x):
    rows.append(j);cols.append(v);vals.append(1 if typ=='F' or typ=='E' and i<2 else -1)
  m=len(rhs);A=sp.coo_matrix((np.array(vals,dtype=float),(rows,cols)),shape=(m,self.n)).tocsr()
  assert self.high.addRows(m,np.full(m,-1.e30),np.array(rhs,dtype=float),A.nnz,A.indptr,A.indices,A.data)==HighsStatus.kOk
  self.data.extend(data)
 def step(self,limitF=300,limitE=1200,limitV=1,show=False):
  h=self.high;t=time.time()
  h.run(); assert 'Optimal'==h.modelStatusToString(h.getModelStatus()),h.getModelStatus()
  lp=time.time()-t
  x=self.wt=np.array(h.getSolution().col_value);cap=x[0]
  rows=[]
  for M,ok in zip(self.F,self.Fok):
   bad=x[M].sum(axis=1)-(M.shape[1]-2)
   idx=np.where(ok & (bad>1e-7))[0]
   if len(idx)>limitF:idx=idx[np.argpartition(bad[idx],-limitF)[-limitF:]]
   ok[idx]=False
   rows.extend(('F',tuple(r)) for r in M[idx].tolist())
  t=time.time()
  for y in violations(self.N,self.b.p,self.b.minlen,self.verts,x,cap,limitV):
   key=tuple(sorted(y))
   if key not in self.seen:self.seen.add(key);rows.append(('V',y))
  di=time.time()-t
  if self.quad:
   Y=x[self.pairs];bad=Y[:,0]+Y[:,1]-Y[:,2]-Y[:,3]
   idx=np.where(self.pok&(bad>1e-7))[0]
   if len(idx)>limitE:idx=idx[np.argpartition(bad[idx],-limitE)[-limitE:]]
   self.pok[idx]=False;rows.extend(('E',tuple(r)) for r in self.pairs[idx].tolist())
  print('%6.2f lp %.3f di %.3f'%(time.time()-self.start,lp,di),'cost',round(cap,9),'rows',len(self.data),'add',Counter(k for k,w in rows),'iter',h.getInfo().simplex_iteration_count,flush=True)
  self.add(rows)
  if not rows:return 'done'
  if cap<2-1.e-7 and not show:return 'failed'
 def solve(self,name,show=False):
  for step in range(200):
   end=self.step(show=show)
   if end:
    tosave={k:v for k,v in vars(self).items() if k!='high'}
    tosave['dual']=np.array(self.high.getSolution().row_dual)
    with open(name+'.pkl','wb') as f:pickle.dump(tosave,f)
    print(end,self.wt[0]);return
if __name__=='__main__':
 for title in sys.argv[1:]:
  kind,i=title[0],int(title[1:])
  base=(Merge if kind.lower()=='m' else Arc)(*Cs[i])
  solver=LP(base,quad=kind.lower()!='b')
  solver.solve(title,kind.isupper())
