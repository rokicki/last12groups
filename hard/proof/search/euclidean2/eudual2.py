from eucontext2 import *
from fractions import Fraction
for arg in sys.argv[1:]:
 q=pickle.load(open(arg+'.pkl','rb'));s=q['s']
 print('word',fmt([s.h[i]for i in s.base[-1]]),q['wt'][0])
 z=[(Fraction(float(-v)).limit_denominator(10000),r)for v,r in zip(q['dual'],q['rows'])if abs(v)>1.e-6];print('support',len(z),Counter((t[0],t[1][0][0]==0)for v,t in z))
 for v,r in z[:20]:
  print(str(v),r[0],*[q['vars'][c]for c,a in r[1]if c])
