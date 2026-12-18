from arc import *
import sys
from exact12 import check
from scipy.optimize import milp,LinearConstraint,Bounds
import json
def linsolve(w,unit=1,integrality=0,mode='none',debug=0):
 n=w.d; N=n
 extra=[]; cs={}
 def var(i):
  nonlocal n
  if i not in cs: cs[i]=n;n+=1
  return cs[i]
 for u,(l,i,r) in enumerate(w.t):
  g=w.pos
  if mode=='sep':extra.append((u,var((0,l,i)),var((1,i,r))))
  if mode=='single':extra.append((u,var(('i',i)),var(('l',l)),var(('r',r))))
  if mode=='cross':extra.append((u,var(('i',i)),var(('lr',l,r))))
  if mode=='one':extra.append((u,var((i,))))
  if mode=='left':extra.append((u,var((l,i))))
  if mode=='right':extra.append((u,var((i,r))))
  if mode=='sepp':extra.append((u,var((0,g[l],i)),var((1,i,g[r]))))
  if mode=='sepc':extra.append((u,var((0,l,g[i])),var((1,g[i],r)),var((2,i))))
  if mode=='sepf':extra.append((u,var((0,min(w.f[l]),i)),var((1,i,min(w.f[r])))))
  if mode=='sepg':extra.append((u,var((0,len(w.f[l]),i)),var((1,i,len(w.f[r])))))
  if mode=='pair':extra.append((u,var((g[l],i,g[r]))))
  if mode=='fact':extra.append((u,var((len(w.f[l]),i,len(w.f[r])))))
  if mode=='ore':extra.append((u,var((min(w.f[l]),i,min(w.f[r])))))
 for step in range(150):
  rows=[]; cols=[]; data=[]
  for j,cc in enumerate(extra):
   for a in cc:rows.append(j);cols.append(a);data.append(1 if a==cc[0] else -1)
  eq=sp.coo_matrix((data,(rows,cols)),shape=(len(extra),n)).tocsr()
  rows=[];cols=[];data=[]
  for j,c in enumerate(w.fcs+w.cycs):
   for a in c:rows.append(j);cols.append(a);data.append(1 if j<len(w.fcs) else -1)
  A=sp.coo_matrix((data,(rows,cols)),shape=(len(w.cycs)+len(w.fcs),n)).tocsr()
  rhs=[(len(f)-2)*unit for f in w.fcs]+[-2*unit]*len(w.cycs)
  obj=[1.]*N+[0.]*(n-N)
  if integrality: obj=[0.]*n
  res=linprog(obj,A,rhs,eq,[0]*len(extra),bounds=[(0,2*unit)]*N+[(None,None)]*(n-N),integrality=[integrality]*N+[0]*(n-N),options=dict(time_limit=12))
  if not res.success:
   if debug:print('fail',res.status)
   return None
  wt=res.x[:N]; old=len(w.hist)
  for kind,iterator in [(w.cycs,w.cycles(wt,2*unit-1e-7)),(w.fcs,w.facecosts(wt/unit))]:
   for c in iterator:
    key=(int(kind is w.cycs),tuple(sorted(c)))
    if key in w.hist:continue
    w.hist.add(key);kind.append(c)
  if debug:print('step',step,len(w.hist),'added',len(w.hist)-old,'time',res.message[:12])
  if len(w.hist)==old:return wt
 return None
if __name__=='__main__':
 a=Arc(*Cs[12]);print(a.solve(),flush=True)
 modes=sys.argv[1:] or ['one','left','right','single','cross','sepg','sepf','sepc','sepp','fact','ore','pair','sep','none']
 for mode in modes:
  wt=linsolve(a,mode=mode)
  if wt is None:print(mode,False,flush=True);continue
  print(mode,np.unique(np.round(wt,4)),flush=True)
  for d in [1,2,3,4,5,6,8,9,10,12]:
   wt=linsolve(a,d,1,mode)
   if wt is None:continue
   wt=dict(zip(a.t,map(int,wt.round())));print(mode,d,'succeeded',flush=True);check(wt,d)
   json.dump([list(k)+[v] for k,v in wt.items()],open(f'weight-{mode}-{d}.json','w'));break
