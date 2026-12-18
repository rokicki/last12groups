"""Evaluate integral Fox determinants modulo a prime splitting all character fields."""
import numpy as np
from itertools import product
import math,time
from cross1 import k,conj,vec,by_a,by_b,rels,rank,roots,inverse
from prep1 import read,primes,bc
import reduced1

def projective():
    left=set(product(range(11),repeat=3))-{(0,0,0)}
    while left:
        v=min(left)
        seen=set()
        more={v}
        while more:
            w=more.pop()
            seen.add(w)
            for m in (conj,by_a,by_b,2*np.eye(3,dtype=int)):
                t=tuple(map(int,np.array(m)@w%11))
                if t not in seen:more.add(t)
        assert seen<=left
        left-=seen
        yield v,len(seen)

def galorbits():
    left=set(range(40))
    while left:
        i=min(left)
        s={g[i] for g in bc.gal}
        assert s<=left and len(s) in (1,2,4)
        left-=s
        yield sorted(s)

def translation(word):
    vp=np.zeros(3,dtype=np.int64)
    i=0
    mat=[np.eye(3,dtype=np.int64)]
    for _ in range(19):mat.append(mat[-1]@np.array(conj)%11)
    assert np.array_equal(mat[-1],mat[0])
    for t in word:
        j=abs(t)-1
        if t<0:i=(i-k[j])%19
        vp=(vp+np.sign(t)*np.array(vec[j])@mat[i])%11
        if t>0:i=(i+k[j])%19
    assert i==0
    return vp

def subgroup(gens,q):
    d=len(gens[0])
    T={i+1:g for i,g in enumerate(gens)}
    T.update({-i:inverse(m,q) for i,m in list(T.items())})
    out=[]
    for word in reduced1.gens:
        M=np.eye(d,dtype=np.int64)
        for t in word:M=M@T[t]%q
        out.append(M)
    return out

def shifts():
    vv=np.stack([translation(g) for g in reduced1.gens])
    out=[(19,np.array(k))]
    for v,e in projective():
        s=vv@v%11
        assert s[0]!=0
        out.append((11,s))
    for l,s in out:
        for word in (rels if l==19 else reduced1.rels):
            assert sum(s[abs(t)-1]*np.sign(t) for t in word)%l==0
    return out

def prefixes(gens,q,relators,which):
    d=len(gens[0])
    T={i+1:g for i,g in enumerate(gens)}
    T.update({-i:inverse(m,q) for i,m in list(T.items())})
    out={}
    for j in which:
        word=relators[j]
        M=np.eye(d,dtype=np.int64)
        terms=[]
        for t in word:
            N=M@T[t]%q
            terms.append((abs(t)-1,t>0,M if t>0 else -N))
            M=N
        assert np.array_equal(M,np.eye(d,dtype=np.int64))
        out[j]=terms
    return out

def equations(pref,ell,shift,q):
    """Use all primitive powers of zeta. Delete the first generator."""
    d=len(next(iter(pref.values()))[0][-1])
    z=roots(q,ell)
    wt=z[(np.arange(1,ell)[:,None]*np.arange(ell))%ell].T[:,:,None,None]
    out={}
    for j,terms in pref.items():
        row=np.zeros((ell-1,len(shift)-1,d,d),dtype=np.int64)
        a=0
        for t,fwd,M in terms:
            if not fwd:a=(a-shift[t])%ell
            if t>0:row[:,t-1]+=wt[a]*M
            if fwd:a=(a+shift[t])%ell
        assert a==0
        out[j]=row.transpose(0,2,1,3).reshape(ell-1,d,-1)%q
    return out

def determinants(eq,rows,q):
    X=np.concatenate([eq[r] for r in rows],axis=1)
    return np.array([rank(M,q,True) for M in X])

if __name__=="__main__":
    q=next(primes())
    bb=read(q)
    print("Galois",list(galorbits()))
    print(list(projective()),shifts())
    start=time.time()
    for case,(ell,shift) in enumerate(shifts()):
        L=rels if ell==19 else reduced1.rels
        m=len(shift)-1
        from itertools import combinations
        opts=list(combinations(range(min(m+5,len(L))),m))
        if len(opts)>60:
            opts=sorted(opts,key=lambda o: math.prod(len(L[j]) for j in o))[:45]+[tuple(range(5,10)),tuple(range(10,15))]
        fails=[[] for r in opts]
        import collections
        best=collections.Counter()
        for i,b in enumerate(bb):
            g=b if ell==19 else subgroup(b,q)
            pr=prefixes(g,q,L,set().union(*opts))
            eq=equations(pr,ell,shift,q)
            for j,rows in enumerate(opts):
                X=np.concatenate([eq[r][0] for r in rows])
                if not rank(X,q,True):fails[j].append(i)
        print(case,"s",round(time.time()-start,2))
        for j in sorted(range(len(opts)),key=lambda j:(len(fails[j]),j))[:8]:
            print(opts[j],len(fails[j]),fails[j])
