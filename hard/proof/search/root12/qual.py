import numpy as np, itertools as it
from rel5 import *
def cands():
 z=np.exp(2j*np.pi*np.arange(12)/12)
 for pat in ['+++--','++-+-']:
  for t in it.product(range(12),repeat=4):
   a=(0,)+t
   if sum(3**k*(1 if io=='+' else -1) for io,k in zip(pat,a))%13:continue
   if mag((pat,a))==13:yield [k if c=='+' else ~k for k,c in zip(a,pat)]
if __name__=='__main__':
 C=list(cands());print('length',len(C))
 open('rels.g','w').write('cands:='+str(C)+';;\n')
