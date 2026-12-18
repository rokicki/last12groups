from polygroup import *
from high import LP
def solve(R,k,Q,full=True):
 p=Poly(R)
 if not p.F:return
 p.setup();print('test',k,outR(R),p.desc(),flush=True)
 p.compat=None;p.options=None
 h=LP(p,Q)
 h.solve(('P' if Q else 'p')+str(k),full)
if __name__=='__main__':
 D=list(pickle.load(open('gauge.pkl','rb')))
 for j in sys.argv[1:]:
  k=int(j[1:]);solve(D[k],k,j[0]=='P')
