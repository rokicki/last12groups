from linproj1 import *
def detshape(a):
 b=[red(w**j)for j in a]
 M=linear(b).applyfunc(red)
 for ids in combinations(range(6),4):
  U=M[ids,:]
  d=[red((-1)**i*U[:,[j for j in range(5) if i!=j]].det()) for i in range(5)]
  if d[-1]!=0:break
 def dnorm(v):return red(v*v.subs(w,1-w))
 def div(a,b):return red(a*b.subs(w,1-w)/dnorm(b))
 D,E,F,u,v=d=[div(h,d[-1]) for h in d]
 assert not any((M*s.Matrix(d)).applyfunc(red))
 c,h,z=[red(b[i]*b[j]*(b[j]-b[i]))for i,j in [(0,1),(1,2),(2,0)]]
 k=red(c*h*z*u*v)
 # scale m01=m12=1
 L=s.Matrix([[D,1,div(div(k,z),red(u*k))],[div(k,c),E,1],[red(u*k),div(k,h),F]])
 N=s.Matrix(3,3,lambda i,j:red(L[i,j]*b[i]**2*b[j]))
 print(a,d,k,dnorm(k),'det',red(L.det()),dnorm(L.det()),flush=True)
 print(L)
 assert not any((L*N-N*L).applyfunc(red))
 x,y=(L**3).applyfunc(red),(N**2).applyfunc(red)
 t=s.Matrix([list(x),list(y)])
 Z=[dnorm(t[:,I].det())for I in combinations(range(9),2)]
 print('eq',s.gcd_list(Z),x,y)
if __name__=='__main__':
 for a in [(0,1,2),(0,1,3),(0,1,4)]:detshape(a)
