from hn import *
import ast
Y=makeY(y)
c=ast.literal_eval(open('hcand9.g').read()[7:-3])
hits=[list(w) for w in c if check(w,Y)]
open('h9s.g','w').write('cands:='+str(hits)+';;\n')
