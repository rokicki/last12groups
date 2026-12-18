"""Construct and independently check 40 absolutely irreducible B modules."""
from collections import deque
from functools import lru_cache
from math import isqrt
import numpy as np
import perfect1 as bc

def roots(q,n):
    assert q>1 and all(q%i for i in range(2,isqrt(q)+1)) and (q-1)%n==0
    for a in range(2,q):
        z=pow(a,(q-1)//n,q)
        if all(pow(z,n//i,q)!=1 for i in range(2,n+1) if n%i==0):
            return np.array([pow(z,i,q) for i in range(n)],np.int64)
    raise ValueError

def independent(X,q):
    """Column indices of an echelon basis."""
    m,n=X.shape
    X=X.copy()
    keep=[]
    for j in range(n):
        i=len(keep)
        nz=np.flatnonzero(X[i:,j])
        if not len(nz):continue
        if nz[0]:X[[i,i+nz[0]]]=X[[i+nz[0],i]]
        X[i,j:]=X[i,j:]*pow(int(X[i,j]),-1,q)%q
        X[i+1:,j:]=(X[i+1:,j:]-X[i+1:,j,None]*X[i,j:])%q
        keep.append(j)
        if len(keep)==m:break
    return np.array(keep,int)

def inverse(X,q):
    m=len(X)
    E=np.hstack((X,np.eye(m,dtype=np.int64)))
    for j in range(m):
        i=j+np.flatnonzero(E[j:,j])[0]
        if i!=j:E[[i,j]]=E[[j,i]]
        E[j,j:]=E[j,j:]*pow(int(E[j,j]),-1,q)%q
        E[:,j:]=(E[:,j:]-(E[:,j,None]-np.eye(m,dtype=np.int64)[:,j,None])*E[j,j:])%q
    I=E[:,m:]
    assert np.array_equal(X@I%q,np.eye(m,dtype=int))
    return I

n=15120
succ=np.array(bc.succ,dtype=np.int32)
assert succ.shape==(3,n)
assert all(np.array_equal(np.sort(s),np.arange(n)) for s in succ)
classes=np.array(bc.classno)
words=[None]*n
words[0]=()
todo=deque([0])
while todo:
    i=todo.popleft()
    for j in range(3):
        t=succ[j,i]
        if words[t] is None:
            words[t]=words[i]+(j,)
            todo.append(t)
assert None not in words
representatives=np.unique(classes,return_index=True)[1]
assert len(representatives)==40

@lru_cache(None)
def right(x):
    a=np.arange(n,dtype=np.int32)
    for j in words[x]:a=succ[j,a]
    return a

def coeftable(i,z,q):
    def ev(terms):
        return sum(v*int(z[t]) for t,v in terms)%q
    tr=np.array([ev(p) for p in bc.chars[i]])
    h=tr[classes]
    f=sum(ev(v)*h[right(x)] for x,v in bc.lines[i])%q
    return int(tr[0]),f

def singlerep(i,z,q,rng,verify=True):
    d,f=coeftable(i,z,q)
    assert 0<d<=36
    for _ in range(20):
        R,C=rng.integers(n,size=(2,2*d+4))
        RC=np.stack([right(int(c))[R] for c in C],axis=1)
        cols=independent(f[RC],q)
        if len(cols)<d:continue
        assert len(cols)==d
        rows=independent(f[RC][:,cols].T,q)
        assert len(rows)==d
        C=C[cols]
        R=R[rows]
        break
    else:raise ValueError("no basis")
    X=np.stack([f[right(int(c))] for c in C],axis=1)
    Y=inverse(X[R],q)
    mats=(Y@X[succ[:,R]])%q
    if verify:
        # All the group elements are tested. The d columns really give
        # an invariant subspace in the regular action of B.
        for s,M in zip(succ,mats):
            assert np.array_equal(X@M%q,X[s])
    return mats

def bmodules(q,verify=True):
    assert q>36**2 and q**2*216<2**63
    z=roots(q,168)
    rng=np.random.default_rng(239)
    reps=[]
    for i in range(40):
        if i in bc.tensors:
            j,k=bc.tensors[i]
            U=np.stack([np.kron(x,y)%q for x,y in zip(reps[j],reps[k])])
        else:
            U=singlerep(i,z,q,rng,verify)
        reps.append(U)
    if verify:
        # Verify character orthogonality and degree sum independently.
        # The conjugacy classes and sizes come from the permutation group.
        traces=[]
        dual=[]
        for U in reps:
            d=U.shape[1]
            ts=[];ds=[]
            for a in representatives:
                M=np.eye(d,dtype=np.int64)
                for j in words[a]:M=M@U[j]%q
                ts.append(M.trace()%q)
                ds.append(inverse(M,q).trace()%q)
            traces.append(ts)
            dual.append(ds)
        sizes=np.bincount(classes)
        assert np.array_equal((np.array(traces)*sizes%q)@np.array(dual).T%q,n*np.eye(40,dtype=int)%q)
        assert sum(X.shape[1]**2 for X in reps)==n
    return reps

if __name__=="__main__":
    import sys
    q=int(sys.argv[1]) if len(sys.argv)>1 else 105337
    reps=bmodules(q)
    print("B degrees", [X.shape[1] for X in reps], "mod",q)
