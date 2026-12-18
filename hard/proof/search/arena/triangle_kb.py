"""Generate the index-k subgroup relators used for kbx18 on arena."""
from pathlib import Path
import sys
from acebig2 import make
from cosets2 import inv,reduce_word

def relators(k,form='pq'):
    s=make(k,form,'tri','Hard',4,0).splitlines()[1]
    return s[len("Group Relators: "):-1].split(',')

def goals(form):
    p,q={'pq':('a','b'),'xq':('aB','b'),'px':('a','Ab'),'pt':('a','AbA')}[form]
    d=(p+q)*3
    U=q+inv(p)
    V=p+q+p
    e=(V+U)*2+inv(V)*2+inv(U)*2
    t=d+p+d+inv(p)
    yield 'STOP_cube',d
    for i in [1,2,3,4,5,6,7,8,9,10,11,12,13,19]:
        yield 'translation_'+str(i),t*i
    for u,g in [('U',U),('V',V),('UV',U+V)]:
        yield 'power19_'+u,g*19
    yield 'equal_both',d+inv(e)
    yield 'commute_both',(d+e)*2
    yield 'diag', U*3+inv(V)*2
    yield 'diag2',U*2+V*5
    yield 'action', V+U*8

if __name__=='__main__':
    k=int(sys.argv[1]);form=sys.argv[2]
    if len(sys.argv)>3:
        Path(sys.argv[3]).write_text(''.join(n+' '+reduce_word(w)+'\n' for n,w in goals(form)))
    print(*relators(k,form))
