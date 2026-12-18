from collections import Counter
from fractions import Fraction
import pickle,sys
for arg in sys.argv[1:]:
 d=pickle.load(open(arg+'.pkl','rb'));b=d['b']
 v=Counter();c=Counter();R=Counter()
 for (k,r),p in zip(d['data'],d['dual']):
  if abs(p)<=1e-8:continue
  R[k,len(r)]+=1
  for i in r:v[i]+=p*(-1 if k=="F" else 1)
 for i,x in v.items():
  l,a,r=b.t[i-1]
  for n,s in [((l,a),1),((a,r),-1)]:
   c[n]+=s*x;c[~n[1],~n[0]]-=s*x
 print(arg,Fraction(float(d['wt'][0])).limit_denominator(200000), R, len(v),sum(abs(x)>1.e-7 for x in v.values()),'min',min(v.values()),'max diversion',max(abs(y)for y in c.values()))
 print([(i,b.t[i-1],round(x,8))for i,x in v.items()if abs(x)>1.e-6][:12])
