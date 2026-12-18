"""Fox tests over a single finite field for the combined class 1 kernel."""
from itertools import product
import ctypes as ct
import time
import numpy as np
from coef1 import bmodules,roots,inverse
from small1 import k,vec,conj,by_a,by_b

rels=((1,1,1,-2,-3,2,-3),(2,2,2,-3,-1,3,-1),
      (3,3,3,-1,-2,1,-2),(3,-2,-2,1,-3,-3,2,-1,-1))
rank1=ct.CDLL('./det1.so').rank1
rank1.argtypes=[ct.c_int,ct.c_int,ct.c_void_p,ct.c_int64,ct.c_int]
rank1.restype=ct.c_int64

def rank(X,q,det=False):
    assert not det or X.shape[0]==X.shape[1]
    M=np.ascontiguousarray(X,dtype=np.int64)
    assert 0<=M.min() and M.max()<q
    return rank1(*M.shape,M.ctypes.data,q,int(det))

def orbits(linear,extra=True):
    if linear:
        left=set(range(19))
        move=lambda t:{7*t%19} if extra else {t}
    else:
        left=set(product(range(11),repeat=3))-{(0,0,0)}
        gens=[np.array(z) for z in ([conj,by_a,by_b] if extra else [conj])]
        move=lambda t:{tuple(map(int,g@t%11)) for g in gens}
    while left:
        w=min(left)
        seen=set()
        more={w}
        while more:
            i=more.pop()
            seen.add(i)
            more.update(move(i)-seen)
        assert seen<=left
        left-=seen
        yield w,len(seen)

def lrep(i,q):
    z=roots(q,19)
    return z[np.array(k)*i%19,None,None]

def vrep(v,q):
    z=roots(q,11)
    h=np.array(v)
    terms=[]
    for _ in range(19):
        terms.append(np.array(vec)@h%11)
        h=np.array(conj)@h%11
    assert np.array_equal(h,v) and len(set(map(tuple,terms)))>1
    return np.stack([np.roll(np.diag(z[w]),s,axis=1) for w,s in zip(np.array(terms).T,k)])

def derivs(X,q):
    d=X.shape[1]
    mat={i+1:g for i,g in enumerate(X)}
    mat.update({-i:inverse(m,q) for i,m in list(mat.items())})
    parts=[]
    for r,word in enumerate(rels):
        M=np.eye(d,dtype=np.int64)
        for t in word:
            Y=M@mat[t]%q
            parts.append((r,abs(t)-1,1 if t>0 else -1,M if t>0 else Y))
            M=Y
        assert np.array_equal(M,np.eye(d,dtype=int))
    return parts

def monomial(X,q):
    ans=[]
    for r,t,sgn,g in derivs(X,q):
        u,w=np.nonzero(g)
        assert np.array_equal(u,np.arange(len(g))) and len(set(w))==len(g)
        ans.append((w,sgn*g[u,w]))
    return ans

def fox(A,B,q,P=None,Q=None):
    """Apply scalar row and column combinations before returning the matrix."""
    if P is None:P=np.eye(4,dtype=np.int64)
    if Q is None:Q=np.eye(3,dtype=np.int64)
    d=len(A[0][0]); e=B[0][-1].shape[0]; i=np.arange(d)
    Z=np.zeros((len(P),len(Q[0]),d,d,e,e),dtype=np.int64)
    for (w,y),(r,t,_,g) in zip(A,B):
        term=y[:,None,None]*g
        for j in range(len(P)):
            for l in range(len(Q[0])):
                c=P[j,r]*Q[t,l]
                if c:Z[j,l,i,w]+=c*term
    return Z.transpose(0,2,4,1,3,5).reshape(len(P)*d*e,len(Q[0])*d*e)%q

def tests(q=105337,all_orbits=False):
    start=time.time()
    reps=bmodules(q)
    bb=[derivs(X,q) for X in reps]
    a1=list(orbits(True,not all_orbits));a2=list(orbits(False,not all_orbits))
    assert sum(n for w,n in a1)==19 and sum(n for w,n in a2)==1330
    print('A orbit counts',len(a1),len(a2),'sizes', [n//19 for w,n in a2])
    print('B degrees',[X.shape[1] for X in reps])
    # Any nonzero determinant suffices. A singular projection is retested
    # on the entire rectangular system, so the result never uses chance.
    P=np.array([[1,0,2,-3],[0,1,5,7]],np.int64)
    Q=np.array([[2,-1],[1,0],[0,1]],np.int64)
    ntest=0;failures=[];fallbacks=0
    for w,size in a1+a2:
        X=lrep(w,q) if isinstance(w,int) else vrep(w,q)
        A=monomial(X,q)
        for j,B in enumerate(bb):
            d=X.shape[1]*reps[j].shape[1]
            need=3 if w==0 and j==0 else 2*d
            ntest+=1
            if need==2*d and rank(fox(A,B,q,P,Q),q,True):continue
            fallbacks+=1
            actual=rank(fox(A,B,q),q)
            assert actual<=need
            if actual!=need:
                failures.append((w,j,d,need-actual))
                print("EXCESS",failures[-1])
        print(w,size,ntest,"tested",fallbacks,"full checks",len(failures),"excess",round(time.time()-start,2),"s")
    print("prime",q,"failures",failures)
    return failures

if __name__=='__main__':
    import sys
    f=tests(*(int(t) for t in sys.argv[1:]))
    assert not f
