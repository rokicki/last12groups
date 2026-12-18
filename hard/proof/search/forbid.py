from high import *
import high

def go(quad,mode):
 b=Arc(*Cs[51]);q=LP(b,quad)
 rev={v:k[1] for k,v in q.tab.items()}
 def center(k):
  if quad:return rev[k][1:3]
  return tuple(b.t[k-1][1:2])
 if mode==0:excl={6,~6}
 elif mode==1:excl={3,6,9,~3,~6,~9}
 elif mode==2:excl={6,~6,3,~3,9,~9,2,~2,5,~5,8,~8}
 def new(*a,**kw):
  for y in violations(*a,**kw):
   if all(c in excl for k in y for c in center(k)):continue
   yield y
 high.violations=new
 q.solve(('Q' if quad else 'B')+'forb'+str(mode),True)
for v in sys.argv[1:]:go(v[0]=='Q',int(v[1:]))
