from minrel import *
from mincore import *
if __name__=='__main__':
 for tag in sys.argv[1:]:
  tt,_,cost=tag.partition('_')
  a=build(tt,list(map(int,cost)) if cost else None)
  q=Minimal(a.p,a)
  print('shape sizes',Counter(len(f)for f,s in q.F),flush=True)
  q.solve('min'+tag)
