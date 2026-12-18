"""Read the three small keep files. No NumPy, GAP or search output otherwise required."""
from itertools import product
from pathlib import Path
def coefficients():
    found=set()
    for v in product(range(-2,3),repeat=6):
        if sum(v)!=1 or sum(i*i for i in v)!=7:continue
        if abs(sum(j*(-1)**k for k,j in enumerate(v)))!=1:continue
        if sum(j*11**k for k,j in enumerate(v))%19:continue
        def norm(sign):
            l=[sign**i*j for i,j in enumerate(v)]
            a,b,c=[l[k]+l[k+3] for k in range(3)]
            return a*a+b*b+c*c-a*b-a*c-b*c
        if norm(1)*norm(-1)!=19:continue
        found.add(v)
    f=(-1,0,1,-1,0,2)
    assert found=={f[k:]+f[:k] for k in range(6)}
    return f
def matrix(p,t,u,v,w):
    assert all(p%k for k in range(2,p))
    assert pow(t,6,p)==1
    def mul(x,y):
        a,b,c,d=x;e,f,g,h=y
        return tuple(z%p for z in (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
    def xi(i):
        if i<0:
            a,b,c,d=xi(~i)
            return d,-b,-c,a
        return u,pow(t,i,p),(u*v-1)*pow(t,-i,p)%p,v
    def scalar(x):
        a,b,c,d=x
        return a!=0 and a==d and not b and not c
    e=(1,0,0,1)
    g=e
    for i in w:g=mul(g,xi(i))
    assert scalar(g)
    g=e
    for k in range(1,2*p+3):
        g=mul(g,xi(0))
        if scalar(g):return k
    raise AssertionError
cases={
 (7,2):(5,4,1,2,5),(7,3):(5,4,1,2,5),
 (9,721):(103,47,29,61,26),(9,757):(103,47,42,74,26),
 (9,2106):(7,3,2,2,4),(9,2150):(7,3,2,2,4),
 (9,2200):(7,2,2,3,7),(9,2289):(7,2,3,2,7)}
if __name__=='__main__':
    f=coefficients()
    tested=set()
    for n in (5,7,9):
        for line in Path(__file__).with_name('keep'+str(n)+'216.txt').read_text().splitlines():
            j,*rest=map(int,line.split());w=rest[:n]
            assert tuple(w.count(k)-w.count(~k) for k in range(6))==f
            if (n,j) not in cases:continue
            p,t,u,v,o=cases[n,j]
            assert matrix(p,t,u,v,w)==o and 19%o
            tested.add((n,j))
            print('length',n,'id',j,'field size',p,'order',o)
    assert tested==cases.keys()
    print('PASS coefficients and eight exclusions')
