import pickle
from round21 import *
d=pickle.load(open('q21.pkl','rb'))
graph=LP(Arc(*Cs[21]), True)
x=d['wt']
print('n',len(x),len(set(x)),min(x),max(x),flush=True)
for scale in [2,4,6,8,10,12,16,24,36,60,120]:
 print('D',scale,flush=True)
 try:
  r=solve(graph,scale,10**9,[max(0,round(v*10**9)) for v in x])
 except (ValueError,AssertionError):
  continue
 print('FOUND',scale,min(r),max(r))
 with open('numeric21.txt','w') as f:
  print(scale,file=f)
  for (tag,p),i in sorted(graph.tab.items()):print(tag,*p,r[i],file=f)
 break
