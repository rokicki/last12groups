"""Class 2 large tables. Run under the cgroup and rlimit in big2.sh."""
import sys,os,time,subprocess,resource
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
from cosets2 import job,inv,reduce_word,conj,ACE

def norm(s):
    s=reduce_word(s)
    while len(s)>=2 and s[0].swapcase()==s[-1]:s=s[1:-1]
    return s

def make(k,form,test,method,workspace,extra):
    if form in ('G','F','Fxy','Fxz'):
        return job(k,form,test,method,workspace,extra)
    # p,q are the order-three generators. The new letters are a,b.
    p,q={
        'pq':('a','b'),
        'xq':('aB','b'),        # a=pq, b=q
        'px':('a','Ab'),        # a=p, b=pq
        'pt':('a','AbA'),       # a=p, b=pqp
    }[form]
    d=(p+q)*3
    t=p+q+p
    r=[p,q]
    for i in range(2,k+1):
        r.append(reduce_word(inv(r[-1])+t+inv(r[-1])))
    rels=[p*3,q*3]
    if k>=3:rels+=[d*2]
    if k>=4:rels+=[(p+q+p+inv(q))*6]
    rels+=[r[k]+t+inv(p)+inv(t)]
    if extra:
        rels+=[w*3 for w in r[2:k]]
        if k==4:rels+=[(d+p)*6,(d+inv(p))*6]
    if test=='tri':sub=[p,d]
    elif test=='two':sub=[d,conj(p,d)]
    elif test=='translation':sub=[d+conj(p,d),d+conj(inv(p),d)]
    elif test=='control':
        rels.append(d)
        sub=[]
    elif test=='cyclic':sub=[inv(p)+q]
    else:raise ValueError(test)
    rels=list(dict.fromkeys(filter(None,map(norm,rels))))
    return ('Group Generators: ab;\nGroup Relators: '+','.join(rels)+';\nSubgroup Generators: '+
            ','.join(map(reduce_word,sub))+f';\nWorkspace: {workspace}M;\nMax: 0;\n{method};\nMess: 200000000;\nEnd;\n')

def run(entry,root,limit):
    s=make(*entry)
    tag='_'.join(map(str,entry))
    (root/(tag+'.in')).write_text(s)
    start=time.time()
    try:
        r=subprocess.run([ACE],input=s,capture_output=True,text=True,timeout=limit)
        out=r.stdout+r.stderr
        res=next((v for v in out.splitlines() if v.startswith(('INDEX','OVERFLOW','INCOMPLETE'))),'ERROR '+str(r.returncode))
    except subprocess.TimeoutExpired as e:
        out=(e.stdout or b'').decode(errors='replace');res='TIMEOUT'
    (root/(tag+'.out')).write_text(out)
    return tag,round(time.time()-start,2),res

def cases():
    for f in ['pq','xq','px','pt']:
        for test in ['tri','two','translation','cyclic']:
            size=7500 if test=='tri' else 3800
            yield (4,f,test,'Hard',size,0)
        yield (4,f,'tri','Felsch',7500,1)
        yield (4,f,'tri','Hard',7500,1)
    for f in ['G','F','Fxy','Fxz']:
        for test in ['local','chain6']:
            yield (4,f,test,'Hard',7500,1)
            yield (4,f,test,'Felsch',3800,0)

if __name__=='__main__':
    root=Path(sys.argv[1]);root.mkdir(exist_ok=False)
    entries=list(cases())
    assert len(entries)==len(set(entries))==40
    assert sum(t[4]*4000000 for t in entries)<850*2**30
    print('ACE MiB total',sum(t[4]*4000000 for t in entries)//2**20,'limits',resource.getrlimit(resource.RLIMIT_AS),flush=True)
    for f in ['pq','xq','px','pt']:
        for e in [0,1]:
            ans=run((4,f,'control','Hard',8,e),root,15)
            print(*ans,flush=True)
            assert ans[-1].startswith('INDEX = 57 ')
    if sys.argv[2]=='controls':sys.exit(0)
    # The previous batch accounts for 24 controls and 40 larger runs.
    # Start at most one new worker per previously completed run.
    entries.sort(key=lambda a: -a[4])
    with ThreadPoolExecutor(40) as pool:
        jobs=[]
        for j,e in enumerate(entries):
            if len(sys.argv)>3:
                while len(Path(sys.argv[3]).read_text().splitlines())<25+j:time.sleep(0.5)
            avail=int(next(z for z in Path('/proc/meminfo').read_text().splitlines() if z.startswith('MemAvailable:')).split()[1])//1024**2
            if avail<380:raise RuntimeError('Less than 380 GiB available')
            jobs.append(pool.submit(run,e,root,int(sys.argv[2])))
        for j in as_completed(jobs):print(*j.result(),flush=True)
