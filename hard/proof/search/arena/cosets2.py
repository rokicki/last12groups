"""Class 2. Coset enumeration of the local dihedral subgroup and short chains."""
from concurrent.futures import ThreadPoolExecutor,as_completed
import subprocess, os, sys, math, time, re
from pathlib import Path

ACE=str(Path.home()/'lastgroup/ace/ace')
def inv(x):return x[::-1].swapcase()
def conj(x,w):return x+w+inv(x)
def reduce_word(s):
    v=[]
    for c in s:
        if v and v[-1]==c.swapcase():v.pop()
        else:v.append(c)
    return ''.join(v)
def job(k,form,test,method,workspace,extra=False):
    if form=='G':
        x='x'; y='axA'; z='Axa'; gs='ax'
        rels=['aaa','ax'+'a'+'x'*k+'aX']
    else:
        x,y,z='xyz'
        if form=='Fxy':z=x+y*k
        if form=='Fxz':y=z+x*k
        gs={'Fxy':'xy','Fxz':'xz','F':'xyz'}[form]
        rels=[a+b*k+inv(c)for a,b,c in [(x,y,z),(y,z,x),(z,x,y)]]
    w=x+y+inv(x)+inv(y)
    ci=[conj(x*i,w) for i in range(8)]
    if extra:
        rels+=[w*2,''.join(ci[:k])*2, ''.join(ci[:k])+inv(conj(inv(z),w))]
        if form=='G':rels+=[(x*k+'a')*6,conj('a',w)+inv(w)]
    if test=='local':sub=[w,conj(x,w)]+(['a'] if form=='G' else [conj(y,w)])
    elif test=='control':sub=[conj(a,w)for a in ['',x,inv(x),inv(z),y+inv(x),x+inv(z)]]
    elif test.startswith('chain'):sub=ci[:int(test[5:])]
    elif test=='shift':sub=[w,'a']
    elif test=='central':sub=[conj(x,w)+w,conj(y,w)+w]
    else:raise ValueError(test)
    rels=[s for s in map(reduce_word,rels) if s]
    lines=[f"Group Generators: {gs};","Group Relators: "+','.join(rels)+";",
           "Subgroup Generators: "+','.join(map(reduce_word,sub))+";",
           f"Workspace: {workspace}M;","Max: 0;",method+";","Mess: 100000000;","End;"]
    return '\n'.join(lines)+'\n'
def go(t,root,seconds):
    k,form,test,method,workspace,extra=t
    name=f"{k}_{form}_{test}_{method}_{workspace}_{int(extra)}"
    data=job(*t)
    (root/(name+'.in')).write_text(data)
    start=time.time()
    try:
        p=subprocess.run([ACE],input=data,text=True,capture_output=True,timeout=seconds)
        output=p.stdout+p.stderr
        record=next((s for s in output.splitlines()if s.startswith(('INDEX','OVERFLOW','INCOMPLETE'))),'ERROR '+str(p.returncode))
    except subprocess.TimeoutExpired as ex:
        record='TIMEOUT';output=str(ex.stdout)
    (root/(name+'.out')).write_text(output)
    return name,round(time.time()-start,3),record
if __name__=='__main__':
    root=Path(sys.argv[1]);root.mkdir(exist_ok=False)
    limit=int(sys.argv[2])
    testnames=['local','chain6','chain5','chain4','central']
    targets=[(4,f,t,m,limit,e)for f in ['F','Fxy','Fxz','G']for t in testnames for e,m in [(False,'Hard'),(True,'Felsch')]]
    tests=[(k,f,'control','Hard',4,e)for f in ['G','F','Fxy','Fxz']for k in [2,3,4] for e in [False,True]]
    with ThreadPoolExecutor(40) as pool:
        for task in as_completed([pool.submit(go,t,root,10)for t in tests]):
            name,dt,answer=task.result()
            print(name,dt,answer,flush=True)
            if not answer.startswith("INDEX"):raise RuntimeError(name)
            if name.startswith('4_'):
                assert int(answer.split()[2])==(228 if '_G_' in name else 76)
        for task in as_completed([pool.submit(go,t,root,int(sys.argv[3]))for t in targets]):
            print(*task.result(),flush=True)
