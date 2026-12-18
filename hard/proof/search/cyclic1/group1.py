import numpy as np, re, sys, time
from pathlib import Path
def get_actions():
    txt=Path(sys.argv[1]).read_text()
    a,b=[np.array([0]+list(map(int,re.findall(r'\d+',s))),np.uint16) for s in re.findall(r'PermList\(\[([^\]]+)\]\)',txt)]
    assert len(a)==len(b)==5893
    return {'a':a,'A':np.argsort(a).astype(np.uint16),'b':b,'B':np.argsort(b).astype(np.uint16)}
def action(w,maps):
    v=np.arange(5893,dtype=np.uint16)
    for c in w:v=maps[c][v]
    return v
def inv(w):return w.swapcase()[::-1]
def gen_small_maps(base,order,maps):
    def code(w):return tuple(action(w,maps)[base])
    L=[w for k in ['bb','abbA','Abba'] for w in [k,inv(k)]]
    perm=[action(w,maps) for w in L]
    ii={code(''):0}; prev=[(-1,-1)]; nodes=list(ii)
    C=np.zeros((6,order),np.uint16)
    for j,node in enumerate(nodes):
        for g,m in enumerate(perm):
            q=tuple(m[p] for p in node)
            if q not in ii:
                ii[q]=len(ii);nodes.append(q);prev.append((j,g))
            C[g,j]=ii[q]
    assert len(nodes)==order
    for g in range(6):assert np.all(C[g,C[g^1]]==np.arange(order))
    alpha=[ii[code('BA'+w+'ab')]for w in L]
    trans=[ii[code('ab'+w+'BA')]for w in L]
    print('order',order,'shift of E,F,G',alpha,'inverse',trans,flush=True)
    return C,prev,alpha,ii
def make(base,order,letter,maps):
    start=time.time()
    C,prev,alpha,ii=gen_small_maps(base,order,maps)
    M=np.empty((order,order),np.uint16)
    M[0]=np.arange(order)
    for j in range(1,order):
        h,g=prev[j]
        M[j]=C[g,M[h]]
    aa=np.zeros(order,np.uint16)
    iv=np.zeros(order,np.uint16)
    # M[j,i] is i*j.
    for j in range(1,order):
        h,g=prev[j]
        aa[j]=M[alpha[g],aa[h]]
        iv[j]=M[iv[h],C[g^1,0]]
    I=np.arange(order)
    assert np.all(M[iv,I]==0) and np.all(aa[aa[aa[aa[aa[aa]]]]]==I)
    for g in range(6):
        assert np.all(aa[C[g]]==M[alpha[g],aa])
    y=[I.astype(np.uint16)]
    for k in range(5):y.append(aa[y[-1]])
    y=np.array(y+list(reversed([iv[k] for k in y])),np.uint16)
    print('mul created',time.time()-start,'fixed',np.sum(aa==I),flush=True)
    np.save('mul'+letter+'.npy',M);np.save('vars'+letter+'.npy',y)
    np.save('base'+letter+'.npy',np.array(list(ii),np.uint16))
    print('saved',time.time()-start,flush=True)
if __name__=='__main__':
    maps=get_actions()
    make([1,12,23],25289,'A',maps)
    make([1261,1262,1263,1264,1265,1303,1573],15120,'B',maps)
