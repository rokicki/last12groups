import sympy as sp,subprocess,itertools
m='abcdefghj'
M=sp.Matrix(3,3,sp.symbols(' '.join(m)))
def sing(Q):return str(sp.expand(Q)).replace('**','^')
def gen(p,full=False):
 x=sp.Symbol('x')
 D=sp.Matrix([[1,1,0],[0,1,0],[0,0,x if p==2 else -1]])
 N=D**2*M*D
 Z=list(M*N-N*M)
 if full:Z+=list(M**3-N**2)
 if p==2:Z.append(x**2+x+1)
 S='ring r='+str(p)+',(x,'+','.join(m)+',z),dp;\n'
 S+='ideal I='+','.join(map(sing,Z))+';\n'
 K='';a,b,c,d,e,f,g,h,j=M
 # cases (d!=0, f!=0 or f=0), (d==0 implies f,g!=0)
 for i,con in enumerate([[d-1,f-1,c],[d-1,f,c-1,g],[d-1,f,c-1,g-1 if False else g-1],[d,f-1,c]]):
  # case 2 normalized g? can use I+qE to arrange h=0, not g=1
  con=[[d-1,f-1,c],[d-1,f,c-1,g],[d-1,f,c-1,h],[d,f-1,c,g-1]][i]
  u=M.det()*([g,h][0])
  for t in ([g,h] if i in (0,) else [[g],[h],[g],[g]][i]):
   K+='ideal J'+str(i)+str(t)+'=std(I+'+ 'ideal('+','.join(map(sing,con))+',z*('+sing(M.det()*t)+')-1));\nJ'+str(i)+str(t)+';\n'
 return S+K+'quit;\n'
if __name__=='__main__':
 for p in (2,3):
  for b in (False,True):
   s=gen(p,b)
   q=subprocess.run(['Singular','-q'],input=s,capture_output=True,text=True,timeout=10)
   print(p,b,len(q.stdout),q.stdout[:450])
