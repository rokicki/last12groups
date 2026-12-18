"""Verify two generating words and an integral polynomial identity for class 1.

No GAP, Groebner basis computation or finite quotient is used in this check.
"""
from pathlib import Path
from collections import defaultdict
from functools import lru_cache

def inv(s):
    return s.swapcase()[::-1]

def reduce_cyclic(w):
    t = []
    for c in w:
        if t and t[-1] == inv(c):
            t.pop()
        else:
            t.append(c)
    while t and t[0] == inv(t[-1]):
        t.pop(0)
        t.pop()
    return ''.join(t)

# Lowercase a,...,f denote x_0,...,x_5, uppercase denotes inverse.
# Use the equations U^2=A V^-1 B, A V=U A, U^3=A B, where
# U=x_i, V=x_(i+3), A=x_(i+4), B=x_(i+1).
def substitutions():
    rules = set()
    for j in range(6):
        u, v, a, b = ['abcdef'[(i+j)%6] for i in (0,3,4,1)]
        for r in (a+inv(v)+b+inv(u)*2, a+v+inv(a)+inv(u), u*3+inv(b)+inv(a)):
            for x in (r,inv(r)):
                for i in range(len(x)):
                    y = x[i:]+x[:i]
                    for k in range(1,len(x)+1):
                        rules.add((y[:k],inv(y[k:])))
    return rules

R = ('XyyXXXyxYxyyXXXyxyX', 'YxxxYYXyxyXYxxxYYxYxxxYY')
def expand(w):
    d = {'x':'A', 'y':'Bf', 'X':'a', 'Y':'Fb'}
    return ''.join(d[c] for c in w)

def check_words():
    rules = substitutions()
    paths = (
        [(2,'bAAA','E'), (0,'EFb','F'), (0,'FF','fAD'), (0,'DbaB','')],
        [(5,'aaaB','e'), (10,'aaaB','e'), (15,'bAB','D'), (13,'Bfe','f'),
         (0,'ffA','Fd'), (11,'aaBd','e'), (0,'eF','Fb'), (0,'Df','aFF'),
         (0,'FBfe','')],
        [(27,'bAAA','E'), (22,'bAAA','E'), (13,'bAAA','E'), (20,'EFb','F'),
         (17,'EFb','F'), (0,'FF','fAD'), (8,'EFb','F'), (2,'baB','d'),
         (12,'FFFd','A'), (5,'DbA','Ea'), (1,'aFFF','D'), (0,'DbA','Ea'),
         (4,'BfEE','C'), (0,'CafA','')])
    for w,path in zip([expand('XYxxxYYX')+'B',expand(R[0]),expand(R[1])],paths):
        w = reduce_cyclic(w)
        for i,left,right in path:
            w = w[i:]+w[:i]
            assert w.startswith(left) and (left,right) in rules
            w = reduce_cyclic(right+w[len(left):])
        assert not w
    (a,b),(c,d) = [[w.count(j)-w.count(j.upper()) for j in 'xy'] for w in R]
    assert a*d-b*c == -19
    print('PASS generator recovery and two relation checks')

# Polynomials in r=tr(X), s=tr(Y), t=tr(XY), with ordinary integer coefficients.
one = {(0,0,0):1}
def total(*terms):
    result = defaultdict(int)
    for sign,poly in terms:
        for key,x in poly.items():
            result[key] += sign*x
    return {k:v for k,v in result.items() if v}

def mon(poly, i=0, j=0, k=0):
    return {(a+i,b+j,c+k):v for (a,b,c),v in poly.items()}

@lru_cache(None)
def mat(word):
    if not word:
        return one, {}, {}, {}
    # Coordinates in I,X,Y,XY. Right multiply by X or Y, then handle inverse.
    p,q,r,s = u = mat(word[:-1])
    if word[-1].lower() == 'x':
        v = (total((-1,q),(1,mon(r,0,0,1)),(-1,mon(r,1,1)),(-1,mon(s,0,1))),
             total((1,p),(1,mon(q,1)),(1,mon(r,0,1)),(1,mon(s,0,0,1))),
             total((1,s),(1,mon(r,1))), total((-1,r)))
        factor = (1,0,0)
    else:
        v = (total((-1,r)),total((-1,s)),total((1,p),(1,mon(r,0,1))),
             total((1,q),(1,mon(s,0,1))))
        factor = (0,1,0)
    if word[-1].isupper():
        return tuple(total((1,mon(g,*factor)),(-1,h)) for g,h in zip(u,v))
    return v

def check_polynomials():
    rows = Path(__file__).with_name('unit1.txt').read_text().splitlines()
    used = set()
    sums = defaultdict(int)
    for row in rows:
        n,i,k,j,a,b,c,z = map(int,row.split())
        assert 0 <= n < 2 and 0 <= i < len(R[n]) and 1 <= k < len(R[n])
        assert 0 <= j < 4 and min(a,b,c) >= 0
        used.add((n,i,k,j))
        w = R[n][i:]+R[n][:i]
        d = total((1,mat(w[:k])[j]),(-1,mat(inv(w[k:]))[j]))
        for t,value in mon(d,a,b,c).items():
            sums[t] += z*value
    assert {i:v for i,v in sums.items() if v} == one
    print('PASS',len(rows),'integer terms from',len(used),'equations sum to 1')

if __name__ == '__main__':
    check_words()
    check_polynomials()
