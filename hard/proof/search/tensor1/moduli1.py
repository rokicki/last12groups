"""Chinese remainder data for whole-block minors. Intermediate files in field1/."""
from twists1 import *
import os,sys
from prep1 import tracetable
P19=[(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]
P11=[tuple(range(5)),tuple(range(5,10)),(0,2,5,7,10),(1,4,6,9,11)]
P=[P19,P11,P11,P11]
S=shifts()
G=list(galorbits())
def degree(i):return bc.chars[i][0][0][1]
def bound(case,trial,bset):
    ell,_=S[case]
    d=degree(bset[0])
    L=rels if ell==19 else reduced1.rels
    count=lambda j:sum(abs(k)!=1 for k in L[j])
    return (ell-1)*len(bset)*d*d*math.prod(count(r) for r in P[case][trial])**d

def count(case,trial,bset):
    b=bound(case,trial,bset)
    a=1
    for i,q in enumerate(primes()):
        a*=q
        if a>2*b:return i+1
    raise ValueError

def getfile(step,i):return "field1/"+step+str(i)+".npz"
def compute(step="first",requested=None):
    target={}
    for case,choices in enumerate(P):
        trials=range(len(choices)) if (case==0 or step=="all") else (range(2) if step=="first" else range(2,len(choices)))
        for t in trials:
            for bset in G:
                if case==0 and bset==[0]:continue
                if requested is not None and (case,bset[0]) not in requested:continue
                for j in bset:target[case,t,j]=count(case,t,bset)
    total=max(target.values())
    print("working on",len(target),"entries with up to",total,"primes")
    start=time.time()
    for i,q in enumerate(list(primes())[:total]):
        bb=read(q);data={}
        for j,b in enumerate(bb):
            for stage in [[0],[1,2,3]]:
                tests={c:[t for t in range(len(P[c])) if target.get((c,t,j),0)>i] for c in stage}
                which=set().union(*(P[c][t] for c in stage for t in tests[c]))
                if not which:continue
                g,L=(b,rels) if stage==[0] else (subgroup(b,q),reduced1.rels)
                pr=prefixes(g,q,L,which)
                for c in stage:
                    if not tests[c]:continue
                    ell,s=S[c]
                    eq=equations(pr,ell,s,q)
                    for t in tests[c]:
                        vals=determinants(eq,P[c][t],q)
                        data[f"c{c}t{t}b{j}"]=vals
        np.savez(getfile(step,i),**data)
        print(i+1,q,len(data),round(time.time()-start,2))
if __name__=='__main__':
    compute(*sys.argv[1:])
