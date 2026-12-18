from norms1 import *

def traceblock(t,h,p):
    ell=len(t)
    return np.array([[t[(i+j)%ell][h*b+c]%p for j in range(ell-1) for c in range(h)]
                     for i in range(ell-1) for b in range(h)],dtype=np.int64)
def report(names):
    todo=check(names)
    with open("field1/norms.json") as f:records=json.load(f)
    assert len(records)==87
    for c,b,N,g in records:
        assert len(N)==(6 if c==0 else 2)
        assert all(n>0 for n in N)
        if g==1:continue
        for p in [23,67,89,571]:
            if g%p==0:
                g=strip(g,p)
                blocks=[traceblock(saved[c,j,b[0]],len(b),p) for j in range(len(N))]
                M=np.hstack(blocks)
                assert rank(M,p)==len(M)
                print("rank",c,b,p,[len(M)-rank(X,p) for X in blocks],"common nullity",len(M)-rank(M,p))
        assert g==1
    print('PASS all 87 families')
if __name__=='__main__':report(['first'])
