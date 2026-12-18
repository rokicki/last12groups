from select1 import *
for selected in [list(range(5,12)),[5,6,9,10,11],list(range(2,12)),list(range(1,12))]:
    base=restrict(Arc(6,'bABAAbABBAA'),selected)
    print(selected,base.n,base.d,flush=True)
    h=LP(base,False)
    h.solve('ss1'+str(selected[0]),False)
    if h.high.getSolution().col_value[0]<1.999999:break
