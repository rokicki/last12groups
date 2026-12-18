from itertools import product
import numpy as np
def allf(n=5):
 q=np.exp(2j*np.pi/12)
 z=q**np.arange(12)
 counts={}
 for tail in product(range(12),repeat=n-1):
  a=(0,)+tail
  if (sum(3**i for i in a[:3])-sum(3**i for i in a[3:]))%13:continue
  w=sum(z**i for i in a[:3])-sum(z**i for i in a[3:])
  v=int(round(abs(np.prod(w))))
  counts.setdefault(v,[]).append(a)
 print([(v,len(counts[v])) for v in sorted(counts)][:25]);print(counts.get(13,[])[:16])
if __name__=='__main__':allf()
