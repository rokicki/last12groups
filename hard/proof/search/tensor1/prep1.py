"""Build finite-field representations of B for the CRT calculation."""
import sys,time,os
from math import isqrt
import numpy as np
from coef1 import bmodules,roots,bc,words,representatives

def primes():
    for i in range(280,1780):
        q=168*11*19*i+1
        if all(q%j for j in range(2,isqrt(q)+1)):yield q

def tracetable(q):
    z=roots(q,168)
    return np.array([[sum(v*int(z[t]) for t,v in w)%q for w in row] for row in bc.chars],np.int64)

def filename(q):return 'field1/b'+str(q)+'.npz'

def build(q):
    tr=tracetable(q)
    b=bmodules(q)
    for i,T in enumerate(b):
        for j,g in enumerate(representatives):
            M=np.eye(len(T[0]),dtype=np.int64)
            for t in words[g]:M=M@T[t]%q
            assert M.trace()%q==tr[i,j]
    np.savez(filename(q),*b)

def read(q):
    with np.load(filename(q)) as f:return [f['arr_'+str(i)] for i in range(40)]

def prepare(count):
    assert len(list(primes()))>=count
    os.makedirs("field1",exist_ok=True)
    start=time.time()
    for i,q in enumerate(list(primes())[:count]):
        build(q)
        print(i+1,q,round(time.time()-start,2))

if __name__=='__main__':
    prepare(int(sys.argv[1]) if len(sys.argv)>1 else 44)
