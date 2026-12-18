import pickle,sys,numpy as np
from math import lcm
from fractions import Fraction as F
import collections
d=pickle.load(open(sys.argv[1]+'.pkl','rb'))
counts=collections.Counter(F(float(v)).limit_denominator(100000).denominator for v in d.values())
D=lcm(60,*counts)
print('unit',D,counts.most_common(9),'err',max(abs(D*v-round(D*v)) for v in d.values()))
p=[round(D*g) for (k,z),g in d.items() if k=='P']
print('P',min(p),max(p), 'width',max(p)-min(p),'sufficient',2*(2*D+max(p)-min(p))/(D/60))
with open('free21.txt','w') as f:
 print(D,59*D//60,file=f)
 for (kind,k),v in sorted(d.items()):print(kind,*k,round(v*D),file=f)
