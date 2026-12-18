from decorate1 import *
from scipy.optimize._highspy._core import _Highs,HighsStatus
class Direct(Decor):
 def __init__(self,b):
    super().__init__(b)
    h=self.h=_Highs()
    for k,v in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex'),('simplex_strategy',1),('dual_feasibility_tolerance',1.e-8),('primal_feasibility_tolerance',1.e-8)]:h.setOptionValue(k,v)
    n=1+2*len(self.pairs);self.zn=n
    self.fe=[];side=np.zeros(self.N,dtype=np.int32)
    start=0
    for row in self.rows:
        m=len(row);f=list(range(n,n+m))
        self.fe.append(f)
        for j in range(m):
            side[start+j]=f[j]
            side[start+m+j]=f[(j+1)%m]
        n+=m;start+=2*m
    self.n=n
    assert h.addCols(n,np.r_[-1.,np.zeros(n-1)],np.zeros(n),np.full(n,2.),0,np.zeros(n,dtype=np.int32),np.zeros(0,dtype=np.int32),np.zeros(0))==HighsStatus.kOk
    self.ve=self.e.copy()
    self.ve[:,3]=2*np.abs(self.sig)-(self.sig>0)
    terms=[('F',tuple(f)) for f in self.fe]
    for j,k in self.pairs:
        terms.append(('E',(int(self.ve[j,3]),int(self.ve[k,3]),int(side[self.ve[j,1]]),int(side[self.ve[k,1]]))))
    self.data=[]
    self.add(terms)
    h.setOptionValue("presolve","off")
 def add(self,terms):
    ll=[];row=[];col=[];data=[]
    for tp,z in terms:
        i=len(ll)
        if tp=='F':ll.append(len(z)-2)
        elif tp=='E':ll.append(0.)
        else:
            ll.append(0.);row.append(i);col.append(0);data.append(1.)
        for j,t in enumerate(z):
            row.append(i);col.append(t)
            data.append(1. if tp=='F' or tp=='E' and j<2 else -1.)
    m=len(ll)
    X=sp.coo_matrix((data,(row,col)),shape=(m,self.n)).tocsr()
    assert self.h.addRows(m,np.full(m,-1e30),np.array(ll),X.nnz,X.indptr,X.indices,X.data)==HighsStatus.kOk
    self.data.extend(terms)
 def run(self,n=200,name="full1",stop=False):
    for j in range(n):
        h=self.h;t=time.time()
        h.run()
        assert h.modelStatusToString(h.getModelStatus())=='Optimal'
        lp=time.time()-t
        x=self.x=np.array(h.getSolution().col_value)
        cap=x[0]
        cuts=[]
        for r in violations(self.N,self.b.p,self.b.minlen,self.ve,x,cap,1,1):
            k=tuple(sorted(r))
            if k not in self.seen:
                self.seen.add(k);cuts.append(('V',r))
        print(j,round(time.time()-self.start,2),round(cap,10),len(self.data),"add",len(cuts),"lp",round(lp,3),"iters",h.getInfo().simplex_iteration_count,flush=True)
        if not cuts or (stop and cap<2-1e-7) or j%10==9:
            self.dual=np.array(h.getSolution().row_dual)
            pickle.dump({k:v for k,v in vars(self).items() if k!='h'},open(name+'.pkl','wb'))
            if not cuts or (stop and cap<2-1e-7):return
        self.add(cuts)
if __name__=='__main__':
 b=restrict(Arc(6,'bbbaBBaa'),[3,4,5])
 a=Direct(b);a.run()
