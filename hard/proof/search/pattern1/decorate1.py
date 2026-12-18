"""Refine the triple weights by transfers between the ends of individual edges."""
from select1 import *
import scipy.sparse as sp
class Decor:
 def __init__(self,b):
    self.b=b;pr,nx=b.pr,b.nx
    groups=defaultdict(list);self.states=[];self.rows=[];self.T=[]
    after=[];before=[];mir=[]
    for f in b.F:
        for nb in it.product(*(b.pre[j] for j in f)):
            L=dict(zip(f,nb))
            R={~i:~nx[L[nx[i]]] for i in f}
            p=len(self.states);n=len(f)
            for h in (L,R):
                terms=[];k=len(self.states)
                ff=list(h)
                for i in ff:
                    a=h[i];j=nx[h[nx[i]]]
                    u=len(self.states);self.states.append((p,i,a,j))
                    mir.append(p+n+ff.index(i) if h==L else p+ff.index(i))
                    self.T.append(1+b.T[a,i,j])
                    after.append(k+ff.index(nx[i]))
                    before.append(k+ff.index(pr[i]))
                    groups[a,i].append(u);terms.append(1+b.T[a,i,j])
                if h is L:self.rows.append(tuple(terms))
    self.T=np.array(self.T)
    e=[];jmap={}
    self.N=len(self.states)
    for u,(_,i,a,j) in enumerate(self.states):
        for v in groups[i,j]:
            jmap[u,v]=len(e)
            e.append((u,v,b.v[i]%b.p,len(e)))
    self.e=np.array(e,dtype=np.int32)
    self.m=len(e)
    self.pairs=pairs=[];self.sig=np.zeros(self.m,int)
    for u,v,t,j in e:
        if self.sig[j]:continue
        k=jmap[before[v],after[u]]
        jm=jmap[mir[v],mir[u]]
        km=jmap[mir[after[u]],mir[before[v]]]
        assert {j,jm}.isdisjoint({k,km})
        pairs.append((j,k));z=len(pairs)
        self.sig[j]=self.sig[jm]=z;self.sig[k]=self.sig[km]=-z
    assert np.all(self.sig)
    print('states',self.N,'corners',b.d,'edge orbits',len(pairs),'edges',self.m)
    self.seen=set();self.V=[];self.act={}
    self.start=time.time()
 def solve(self,limit=120,rate=60,name=None):
    b=self.b;T=self.T;sig=self.sig
    for j in range(limit):
        n=b.d+1+len(self.act);ii=[];jj=[];vv=[];rhs=[]
        for f in self.rows:
            ii.extend([len(rhs)]*len(f));jj.extend(f);vv.extend([1]*len(f));rhs.append(len(f)-2)
        for p,k in self.act.items():
            for h,c in zip(self.pairs[p-1],[-2,2]):
                u,v,*_=self.e[h]
                ii.extend([len(rhs)]*3);jj.extend((T[u],T[v],k));vv.extend((-1,-1,c));rhs.append(0.)
        fcount=len(rhs)
        for r in self.V:
            ii.append(len(rhs));jj.append(0);vv.append(1)
            for a in r:
                p=sig[a]
                ii.append(len(rhs));jj.append(T[self.e[a,0]]);vv.append(-1)
                z=self.act.get(abs(p))
                if z:
                    ii.append(len(rhs));jj.append(z);vv.append(-1 if p>0 else 1)
            rhs.append(0.)
        A=sp.coo_matrix((vv,(ii,jj)),shape=(len(rhs),n)).tocsr()
        sol=linprog([-1]+[0]*(n-1),A,rhs,bounds=[(0,2)]*(1+b.d)+[(-2,2)]*len(self.act),method='highs')
        assert sol.success
        cap=sol.x[0]
        zz=np.zeros(len(self.pairs)+1)
        for p,k in self.act.items():zz[p]=sol.x[k]
        x=sol.x[T]
        w=(x[self.e[:,0]]+x[self.e[:,1]])/2+np.sign(sig)*zz[abs(sig)]
        assert w.min()>-1.e-7
        dual=-sol.ineqlin.marginals[fcount:]
        score=Counter()
        for r,g in zip(self.V,dual):
            if abs(g)>1e-8:
                for a in r:
                    p=sig[a]
                    if abs(p) not in self.act:score[abs(p)]+=g*np.sign(p)
        newc=0
        for p,a in sorted(score.items(),key=lambda z:-abs(z[1])):
            if abs(a)<1e-8 or newc>=rate:break
            self.act[p]=b.d+1+len(self.act);newc+=1
        t=time.time();newr=0
        for r in violations(self.N,b.p,b.minlen,self.e,w,cap,1,0):
            key=tuple(sorted((T[self.e[h,0]],int(sig[h])) for h in r))
            if key in self.seen:continue
            self.seen.add(key);self.V.append(r);newr+=1
        print(j,round(time.time()-self.start,2),round(cap,10),'variables',n,'cycles',len(self.V),'add',newc,newr,'time',round(time.time()-t,2),flush=True)
        if (not newc and cap<2-1e-7) or (not newc and not newr):
            self.sol=sol;self.w=w;self.dual=dual;self.score=score
            if name:pickle.dump(self,open(name+'.pkl','wb'))
            break
if __name__=='__main__':
 for tags in sys.argv[1:]:
    c,s=tags.split('/')
    b=restrict(Arc(*{'1':(6,'bbbaBBaa'),'5':Cs[51],'21':Cs[21]}[c]),list(map(int,s)))
    a=Decor(b);a.solve(name='D'+c+'s'+s)
