from tr2 import *
from pathlib import Path
import time,subprocess
def source(n,h=0):
 L=Path('char'+n+'.txt').read_text().splitlines()
 if int(L[0])!=2:raise ValueError(n)
 w=[''.join({1:'x',2:'y',-1:'X',-2:'Y'}[int(i)] for i in q.split()) for q in L[1:]]
 polys=[]
 for r in w:
  polys.extend(str(t).replace('**','^') for t in mat(r,False)[1:] if t!=0)
 S='ring r='+str(h)+',(a,b,c),dp;\noption(redSB);\nideal I='+',\n'.join(polys)+';\nideal A=std(I);\nsize(A);dim(A);vdim(A);\nA;\nquit;\n'
 return S
def go(n,h=0):
 start=time.time()
 S=source(n,h)
 out=subprocess.run(['Singular','-q'],input=S,text=True,capture_output=True,timeout=80)
 z=out.stdout+out.stderr
 Path('ideal'+n+'_'+str(h)+'.txt').write_text(z)
 print(n,h,round(time.time()-start,3),z[:99].replace('\n',' '),flush=True)
if __name__=='__main__':
 for n in sys.argv[1:]:
  go(n,1013);go(n)
