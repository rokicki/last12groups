import pickle,sys,numpy as np
from high import violations
from math import lcm
from fractions import Fraction
for arg in sys.argv[1:]:
 d=pickle.load(open(arg+'.pkl','rb'))
 D=lcm(*(Fraction(v).limit_denominator(10**6).denominator for v in d['x']))
 print('unit',D,flush=True)
 if D>10**10:continue
 xx=(d['x']*D).round().astype('int64')
 print('maxerr',np.max(np.abs(xx-d['x']*D)),'LP excess',max(sum(xx[i]*s for i,s in terms)-v*D for terms,v in zip(d['rr'],d['rh'])))
 print('walk bad',len(list(violations(d['N'],4,3,d['verts'],xx.astype(float),2*D,5))))
 fname='extra'+str(d['h'])+'.txt'
 with open(fname,'w') as f:
  print(D,xx[0],file=f)
  for tag,ids in sorted(d['extra']):
   if tag=='Z':continue
   print(tag,*ids,xx[d['tab'][tag,ids]],file=f)
