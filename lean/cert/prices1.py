"""Flatten the existing class 1 price suggestions into integer records.

Print all records in both directions when the Lean lookup uses orientation.
These are candidate prices only. The Lean tests do not rely on the encoder.
"""
from pathlib import Path
import sys
from shelling import SEARCH

sys.path.insert(0, str(SEARCH / "crown1"))
from charges import prices, encode, shift, reflect
from large import reverse_state

B = 2**42


def digit(t):
    if not t:
        return 0
    return t[0]+1 if len(t)==1 else 6+5*t[0]+t[1]


def surname(g):
    p,m = g
    return encode(p) + (sum(z<<i for i,z in enumerate(m))<<35)


def code(g):
    return (g if isinstance(g,int) else surname(g)) + 3


def reverse(n):
    if n < 4:
        return n
    p = [(n >> (5*j))%32 for j in range(6)]
    v = n >> 35
    assert n >> 30 & 31 == 1
    q = 1
    for z in p:
        q = 32*q+z
    m = sum((v>>j & 1)<<((-j)%6) for j in range(6))
    return q + (m<<35)


def plain(s,f,y,x,t):
    a,b,c = t
    front = ((s*32+digit(y))*32+digit(x))*32+digit(f)
    return ((front*65536+a+3)*65536+b+3)*65536+c+3


def direct(kind,j,t,w,l,r):
    def side(z):
        if kind=="S":
            return z,()
        return z
    a,x = side(l)
    b,y = side(r)
    for rev in [False,True]:
        if rev:
            w=reflect(w)
            a,b,x,y=reverse(b),reverse(a),y,x
        mode=((int(j==2)*8+t+3)*1024+digit(x)*32+digit(y))
        yield ((mode*B+surname(w))*B+a+3)*B+b+3


def source(p,a,b,u):
    g,t=u
    return ((p*32+digit(a))*32+digit(b))*B+code(g or t)


def link(v,h):
    t,m,a,b=v
    return (((digit(t)*2+m)*2+h)*B+code(a))*B+code(b)


def compress(table):
    out = {}
    def add(section,z,v):
        assert abs(v)<2**31
        k=(z<<2)+section
        assert out.setdefault(k,v)==v
    for (t,*k),v in table.items():
        if t=="q":
            add(0,plain(*k),v)
        elif t in ("H","S"):
            for key in direct(t,*k):
                add(1,key,v)
        elif t=="N":
            r,=k
            add(2,source(*r),v)
            add(2,source(*reverse_state(r)),-v)
        else:
            assert t=="X"
            a,b=k
            for h,(i,j) in enumerate([(b,a),(a,b)]):
                u=link(i,h)
                w=link(j,h)
                assert max(u,w)<2**96
                add(3,(u<<96)+w,v)
    return out


if __name__=="__main__":
    prices1,unit=prices()
    assert unit==10**8
    packed=compress(prices1)
    text="".join(str((k<<32)+v+2**31)+"\n" for k,v in packed.items())
    path=Path(__file__).resolve().parent / "prices1.txt"
    path.write_text(text,encoding="ascii")
    print(path.name,len(packed),len(text))
