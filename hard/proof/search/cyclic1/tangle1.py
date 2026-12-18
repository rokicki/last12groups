from piece1 import *
from select1 import restrict
def build(title):
 if title.startswith('T'):return Arc(3,'bbbaBaBAbaBa')
 if title.startswith('U'):return Arc(3,'bbbaBaBAbaBa')
 return Arc(*getname(title))
class Tagged(Piece):
 def __init__(self,b,mode='ends',sgn=False):
  self.b=b;self.r=b.w.m;self.w=b.w;self.p=b.p;self.minlen=b.minlen
  pr=b.pr;nx=b.nx
  def sides(i):return len(b.arc[i]),len(b.arc[nx[i]])
  def tag(i):
   a,c=sides(i);n=len(b.f[i])
   if mode=='ends':return (b.pos[i],a,c)
   if mode=='all':return (i,)
   if mode=='degree':return (b.pos[i],n)
   if mode.startswith('deg'):return (b.pos[i],int(n<=int(mode[3:])))
   if mode.startswith('end'):return (b.pos[i],a,c,int(n<=int(mode[3:])))
   if mode.startswith('at'):
    return (b.pos[i],a,c) if str(abs(b.pos[i] if i>=0 else ~b.pos[i])) in mode[2:] else (b.pos[i],0,0)
   return (b.pos[i],)
  d={i:tag(i)for i in b.C}
  node={(l,i):(d[l],d[i],len(b.arc[i])) for l,i in b.nodes}
  self.names=[None];self.ix={}
  def var(key):
   if key not in self.ix:self.ix[key]=len(self.names);self.names.append(key)
   return self.ix[key]
  self.F=b.F
  self.nodes=list(dict.fromkeys(node.values()));self.N=len(self.nodes)
  ix={a:j for j,a in enumerate(self.nodes)}
  pair={g:ix[v]for g,v in node.items()}
  edges=set()
  self.rows=[];self.faces=[]
  for f in b.F:
   opts={i:list(dict.fromkeys((pair[l,i],pair[pr[i],nx[l]])for l in b.pre[i]))for i in f}
   if not all(opts.values()):continue
   mats=[]
   def mirror(j):
    l,i,L=self.nodes[j]
    return ix[mirmap[i],mirmap[l],L]
   mirmap={d[i]:d[~i]for i in b.C}
   assert all(mirmap[d[t]]==d[~t] for t in b.C)
   for i in f:
    M=[]
    for x,_ in opts[i]:
     row=[]
     for _,y in opts[nx[i]]:
      a=mirror(y);c=mirror(x)
      k=var(min((x,y),(a,c)))
      edges.add((x,y,b.v[i]%b.p,k))
      edges.add((a,c,(-b.v[i])%b.p,k))
      row.append(k)
     M.append(row)
    mats.append(np.array(M,dtype=np.int32))
   self.faces.append(mats)
  self.verts=np.array(sorted(edges),dtype=np.int32)
  self.m=len(self.names)
  self.F=self.faces
  for j,mats in enumerate(self.faces):
   k=min(range(len(mats)),key=lambda i:len(mats[i]))
   mats=mats[k:]+mats[:k]
   for start in range(len(mats[0])):
    for pos,M in enumerate(mats):
     for (a,c),v in np.ndenumerate(M):
      if not pos and a!=start or pos==len(mats)-1 and c!=start:continue
      z=[(int(v),1)]
      if pos:z.append((var(('f',j,start,pos,a)),1))
      if pos<len(mats)-1:z.append((var(('f',j,start,pos+1,c)),-1))
      self.rows.append((len(mats)-2 if pos==len(mats)-1 else 0,z))
  self.n=len(self.names)
if __name__=='__main__':
 for title in sys.argv[1:]:
  t,mode=title.split('-')
  b=build(t)
  q=Tagged(b,mode)
  q.solve(title)
