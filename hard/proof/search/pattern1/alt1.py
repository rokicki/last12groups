from high import *
def candidates():
 return [('old','bbbaBBaa'),('square','bABAAbABBAA'),('cube','aabaBaabaBaaba')]
if __name__=='__main__':
 for name,r in candidates():
  b=Arc(6,r)
  print(name,r,b.n,b.d,len(b.nodes),[(k,len(f))for k,f in enumerate(b.F)])
  if name=='square':LP(b,False).solve('sqsfull',False)
