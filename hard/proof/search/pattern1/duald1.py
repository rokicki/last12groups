from decorate1 import *
from fractions import Fraction
from scipy.optimize import linprog
import sympy as sy

def bound(a):
 R=[r for r,y in zip(a.V,a.dual) if y>1e-8]
 print("active",len(R))
 B=np.zeros((1+len(a.pairs),len(R)),dtype=int)
 B[0]=1
 cost=[]
 for i,r in enumerate(R):
    v=0
    for t in r:
        p=a.sig[t]
        B[abs(p),i]+=np.sign(p)
        c=a.states[a.e[t,0]][1]
        d=len(a.b.f[c])
        v+=Fraction(d-2,d)
    cost.append(v)
 B=B[np.any(B!=0,axis=1),:]
 print("matrix",B.shape)
 y=np.array([z for z in a.dual if z>1e-8])
 print('objective',y@np.array(cost,dtype=float),'diff',np.max(abs((B@y)[1:])))
 opts=[np.zeros(len(R)),np.array(cost,dtype=float)]
 for f in opts:
    sol=linprog(f,A_eq=B,b_eq=[1.]+[0.]*(len(B)-1))
    inds=np.where(sol.x>1.e-8)[0]
    print("sparse",len(inds),sol.x@np.array(cost,dtype=float))
    Bt=sy.Matrix(B[:,inds].tolist())
    ans=sy.linsolve((Bt,sy.Matrix([1]+[0]*(len(B)-1))))
    vv=list(ans)[0]
    if any(z.free_symbols for z in vv):continue
    assert all(z>0 for z in vv)
    M=sy.ilcm(*[z.q for z in vv])
    z=sum(e*cost[i]for e,i in zip(vv,inds))
    print("rational",z,"den",M,"gap",(2-z)*M,"largest",max(vv)*M)
    if z<2:
        txt=[]
        for p,i in zip(vv,inds):
            states=[a.states[a.e[k,0]][:2] for k in R[i]]
            F={}
            for j in range(a.N):
                f,k,r,s=a.states[j]
                if f in {v[0]for v in states}:F.setdefault(f,{})
                if k>=0 and f in F:F[f][k]=r
            txt.append([int(p*M),[(k,tuple(F[f].values()))for f,k in states]])
        with open('obstruct1.txt','w')as h:
            for n,w in txt:print(n,' '.join(str(k)+','+','.join(map(str,l)) for k,l in w),file=h)
if __name__=='__main__':bound(pickle.load(open('D1s345.pkl','rb')))
