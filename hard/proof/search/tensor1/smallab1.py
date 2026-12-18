"""Exact upper bound 19 for the abelianization at index 90720."""
from middata1 import volt,rels
import numpy as np
import math,time
from norms1 import intdet

def rows():
    # Use a voltage +/-1 generator for the spanning tree.
    j=next(i for i,t in enumerate(volt) if t in (1,5))
    n=len(volt)
    X=np.zeros((len(rels),n,6),np.int32)
    for r,w in enumerate(rels):
        s=0
        for k in w:
            i=abs(k)-1
            if k<0:s=(s-volt[i])%6
            X[r,i,s]+=1 if k>0 else -1
            if k>0:s=(s+volt[i])%6
        assert s==0
    keep=np.ones(6*n,dtype=bool)
    keep[j*6:j*6+5]=False
    Y=np.empty((len(rels),6,6*n-5),np.int32)
    for k in range(6):
        Y[:,k]=np.roll(X,k,axis=2).reshape(len(rels),6*n)[:,keep]
    return Y.reshape(len(rels)*6,-1)

def pick(binary,n,order):
    pivots=[0]*n
    found=[]
    for j in order:
        z=binary[j]
        while z:
            k=z.bit_length()-1
            if not pivots[k]:
                pivots[k]=z
                found.append(j)
                break
            z^=pivots[k]
        if len(found)==n:return found
    raise ValueError("insufficient rank modulo two")

def check():
    start=time.time()
    Y=rows()
    m,n=Y.shape
    print("integer matrix",m,n,"range",Y.min(),Y.max())
    bits=[int.from_bytes(r,'little') for r in np.packbits(Y%2,axis=1,bitorder='little')]
    rng=np.random.default_rng(31415)
    a=0
    for t in range(30):
        order=np.arange(m) if t==0 else rng.permutation(m)
        ids=pick(bits,n,order)
        M=Y[ids]
        d=abs(intdet(M))
        assert d%19==0
        a=math.gcd(a,d)
        print(t+1,"det bits",d.bit_length(),"gcd",str(a)[:70],"seconds",round(time.time()-start,2))
        if a==19:
            print("PASS smaller kernel, abelianization C19")
            return
    raise ValueError("more minors required")
if __name__=='__main__':check()
