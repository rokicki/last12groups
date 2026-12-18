from triangle import inv,red,norm,z,T
def free(w):
 a=[]
 for i in w:
  if a and i.swapcase()==a[-1]:a.pop()
  else:a.append(i)
 return ''.join(a)
def cyc(w):
 w=free(w)
 while w and w[0].swapcase()==w[-1]:
  w=w[1:-1]
 return w
def canon(w):
 w=cyc(w)
 return min((s[i:]+s[:i] for s in [w,inv(w)] for i in range(len(s))),default='')
def morph(w,x,y):
 g=dict(x=x,y=y,X=inv(x),Y=inv(y))
 return free(''.join(g[i] for i in w))
def shift(w,k=1):
 for i in range(k%3):
  w=morph(w,'y','YX')
 return w
def tor(w):
 i=0;v=''
 for c in w:
  if c=='A' or c=='B':i-=1
  if c=='b' or c=='B':v+=shift('x' if c=='b' else 'X',i)
  if c=='a' or c=='b':i+=1
 return free(v),i%3
def point(w):
 return (w.count('x')-w.count('X'),w.count('y')-w.count('Y'))
def vec(w):
 a,b=point(w)
 return (a+11*b)%19
def poly(w):
 x=y=0;v=[]
 for c in w:
  a,b=point(c)
  x+=a;y+=b
  v.append((x,y))
 return v
M=[tor(a)[0] for a in z[:5]]
d=tor('ab'*3)[0]
B=tor('abaB'*3)[0]
R=tor(z[4]+T+'A'+inv(T))[0]
if __name__=='__main__':
 for a in M+[d,B,R,shift(R),shift(R,2)]:
  print(len(a),a,point(a),vec(a),len(cyc(a)),canon(a))
