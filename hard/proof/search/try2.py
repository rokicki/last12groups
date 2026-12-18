from checker import *
def add(k,big=False):
 from scipy.optimize import linprog
 A=[];b=[]
 # unknowns endpoint weight at initial and terminal ends of boundary arc glued to i, just one outer arc per corner, no doubles
 n=len(pos);edges=[i for i in range(n) if i not in (5,7)]
 def at(i,side): return i+side*n
 for i in edges:
  a=[0]*(2*n); a[i]=a[n+i]=1; A.append(a); b.append(budget[i]+6)
 def test(i,j,g):
  a=[0]*(2*n); a[i+n]=a[pr.index(j)]= -1
  # terminal endpoint outer gluing to positive i, initial at arc after j. path in link: (-BOUND, j, x, y,...,i). outgoing pos i terminal crosses negative boundary then initial...
  A.append(a);b.append(g-12)
 for j in range(n):
  if pr.index(j) not in edges:continue
  D={(j,(turn[j]-k)%6):0}
  for r in range(1,8):
   M={}
   for (u,a),v in D.items():
    for m in range(n):
     if not valid(u,m):continue
     for z in range(n):
      if not valid(pr.index(m),pr.index(z)): continue
      g=v+int(T[u][m][1])+int(T[pr.index(m)][pr.index(z)][0])
      h=(z,(a-turn[m]+turn[z])%6); M[h]=min(M.get(h,1000),g)
   D=M
   for i in edges:
    if (i,0) in D:test(i,j,D[i,0])
 res=linprog([0]*2*n,A,b,bounds=(1,None))
 print(k,res.success,res.x)
for k in [2,3,5]:add(k)
