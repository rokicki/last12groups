from pathlib import Path
from itertools import combinations
import subprocess
ace=next((Path.home()/'gapcompile3/gap-4.13.0/pkg/ace/bin').glob('*/ace'))
def inv(s):return s[::-1].swapcase()
W='xyXY'
def conj(h):return h+W+inv(h)
def search(G,ex='',K=4,N=1,strategy='Hard'):
 sub=','.join(map(conj,G))
 rels=','.join(a+b*K+c.upper() for a,b,c in ('xyz','yzx','zxy'))+ex
 s=f'Group Generators: xyz;\nGroup Relators: {rels};\nSubgroup Generators: {sub};\nWorkspace: {N}M;\nMax: {N*150000};\n{strategy};\nEnd;\n'
 res=subprocess.run([ace],input=s,text=True,capture_output=True,timeout=8)
 return next((r for r in res.stdout.splitlines() if r.startswith(('INDEX','OVERFLOW'))),res.stdout[:200])
if __name__=='__main__':
 for g in [('',*'xyXYZ'),('','x','X','Z','yX','xZ'),('',*'xyXY','xZ'), ('','x','X','Z','yX'),('','x','X','Z','xZ'),('','x','X','Z','xZ','xx'),('','x','X','y','z','Z')]:
  print(g,search(g))
