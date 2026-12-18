import pickle,sys
from fractions import Fraction
from collections import Counter
for fn in sys.argv[1:]:
 d=pickle.load(open(fn+'.pkl','rb'))
 b=d['b'];print(fn,b.F,'vals',[(i,b.arc[i],b.v[i]) for i in range(b.n)])
 rev={v:k for k,v in d['tab'].items()}
 aa=Counter()
 for (typ,k),v in zip(d['data'],d['dual']):
  if abs(v)<1.e-7:continue
  g=Fraction(-v).limit_denominator(100000)
  if typ in ('F','V'):
   if d['quad']: print(typ,g,*(rev[u][1] for u in k))
   else:print(typ,g,*(b.t[u-1] for u in k))
  aa[typ]+=g
 print(aa)
