"""Exact trace-pairing determinant norms from bounded CRT."""
from moduli1 import *
from coef1 import independent
import ctypes as ct
from functools import lru_cache
import json
if hasattr(sys,"set_int_max_str_digits"):sys.set_int_max_str_digits(100000)
exact=ct.CDLL("./det1.so").integer_det
exact.argtypes=[ct.c_int,ct.POINTER(ct.c_char_p),ct.c_char_p,ct.c_int]
exact.restype=ct.c_int

def intdet(a):
    cap=50000
    n=len(a)
    vals=(ct.c_char_p*(n*n))(*(str(x).encode() for r in a for x in r))
    out=ct.create_string_buffer(cap)
    assert exact(n,vals,out,cap)
    return int(out.value)

saved={}
qs=list(primes())
@lru_cache(None)
def tab(q):return tracetable(q)
@lru_cache(None)
def powertrace(ell,q):
    return roots(q,ell)[np.arange(ell)[:,None]*np.arange(1,ell)[None,:]%ell]

@lru_cache(None)
def pair(bset,q):
    b=list(bset)
    h=len(b)
    cols=independent(tab(qs[0])[b],qs[0])
    assert len(cols)==h
    basis=tab(q)[b][:,cols]
    return (basis[:,:,None]*basis[:,None,:]%q).reshape(h,h*h)

def traces(ell,bset,X,q):
    # X[t-1,j] is the determinant for zeta^t and the j-th
    # Galois conjugate of the ordinary B character.
    return powertrace(ell,q)@(X@pair(bset,q)%q)%q

def crt(data,limit):
    n=len(data)
    m=math.prod(qs[:n])
    assert m>2*limit
    factors=[(m//q)*pow(m//q,-1,q) for q in qs[:n]]
    def reconstruct(vals):
        a=sum(int(z)*v for z,v in zip(vals,factors))%m
        if 2*a>m:a-=m
        assert abs(a)<=limit,(a,limit)
        return a
    return [[reconstruct(v) for v in row] for row in np.stack(data,axis=-1)]

def weighteddet(t,h):
    ell=len(t)
    return intdet([[t[(i+j)%ell][h*b+c] for j in range(ell-1) for c in range(h)]
                     for i in range(ell-1) for b in range(h)])

@lru_cache(None)
def base(ell,bset):
    d=degree(bset[0])
    h=len(bset)
    t=traces(ell,bset,np.ones((ell-1,h),dtype=np.int64),qs[0])
    value=weighteddet(crt([t],(ell-1)*h*d*d),h)
    assert value!=0
    return value

def norm(case,t,bset,dataset):
    ell,_=S[case]
    h=len(bset);bset=tuple(bset)
    ts=[];checks=[]
    for i in range(count(case,t,bset)):
        q=qs[i]
        dets=np.stack([dataset[i][f"c{case}t{t}b{j}"] for j in bset],axis=1)
        ts.append(traces(ell,bset,dets,q))
        checks.append(math.prod(map(int,dets.flat))%q)
    T=crt(ts,bound(case,t,bset))
    saved[case,t,bset[0]]=T
    den=base(ell,bset)
    numerator=weighteddet(T,h)
    n,r=divmod(numerator,den)
    assert r==0 and n>=0
    assert all(n%q==y for q,y in zip(qs,checks))
    return n

def datasets(names):
    dat=[]
    for s in names:
        for i in range(len(qs)):
            if not os.path.exists(getfile(s,i)):break
            if len(dat)<=i:dat.append({})
            with np.load(getfile(s,i)) as f:dat[i].update(dict(f))
    return dat

def strip(n,r):
    while n>0 and n%r==0:n//=r
    return n

def check(names):
    start=time.time()
    dataset=datasets(names)
    print("fields",len(dataset),"data",sum(map(len,dataset)))
    todo=[];record=[];residuals={}
    for case,opts in enumerate(P):
        ell,_=S[case]
        for b in G:
            if case==0 and b==[0]:continue
            ns=[]
            for t in range(len(opts)):
                if f"c{case}t{t}b{b[0]}" not in dataset[0]:continue
                ns.append(norm(case,t,b,dataset))
            g=strip(math.gcd(*ns),ell)
            record.append([case,b,ns,g])
            if g!=1:
                todo.append((case,b[0]));residuals[case,b[0]]=g
            print(case,b,"bits",[n.bit_length() for n in ns],"residual",str(g)[:100])
    print("time",round(time.time()-start,2),"s",len(record),"cases")
    print("todo",todo)
    print("residuals",residuals)
    with open('field1/norms.json','w') as f:json.dump(record,f)
    return todo

if __name__=='__main__':check(sys.argv[1:] or ['first'])
