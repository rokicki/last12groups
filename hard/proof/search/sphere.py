from arc import *
w=Arc(*Cs[51]);pre=w.pre;nx=w.nx;pr=w.pr
F=dict(A=((7,8,9),(-6,-2,6)),B=((7,8,9),(-6,2,3)),C=((4,5,6),(5,-8,6)),D=((4,5,6),(8,-8,1)),E=((0,1,2,3),(8,-9,5,7)))
V={'X':(7,3,9,-5,-6),'Y':(-9,1,6,9,-5),'Z':(8,0,-8,5,2),'U':(6,)*6}
def inverse(f):return f.swapcase()
def flip(v):return tuple(~i for i in reversed(v))
for f,(t,s) in list(F.items()):
 L=dict(zip(t,s))
 F[inverse(f)]=flip(t),tuple(~nx[L[nx[~i]]] for i in flip(t))
for f,s in list(V.items()):V[inverse(f)]=flip(s)
L={(f,i):l for f,(t,s) in F.items() for i,l in zip(t,s)}
T={(f,i):(l,i,nx[L[f,nx[i]]]) for (f,i),l in L.items()}
VV={(g,j):(v[j-1],i,v[(j+1)%len(v)]) for g,v in V.items() for j,i in enumerate(v)}
K={z:[a for a,b in VV.items() if b==t] for z,t in T.items()}
J={z:[a for a,b in T.items() if b==t] for z,t in VV.items()}
def vadv(g,j,k):return g,(j+k)%len(V[g])
def opp(f,i):
 return [(g,k) for (g,k),h in L.items() if k==nx[L[f,i]] and h==pr[i]]
def pair_ok(f,i,g,k):
 # at endpoint i v sequence is left pr[k],i, at start pr[i],k
 return any(vadv(a,b,-1) in K[g,pr[k]] for a,b in K[f,i]) and any(vadv(a,b,-1) in K[f,pr[i]] for a,b in K[g,k])
def pairs(f,i):
 return [(g,k) for g,k in opp(f,i) if pair_ok(f,i,g,k)]
if __name__=='__main__':
 for (f,i),ls in K.items():
  if f.isupper():print((f,i),T[f,i],ls,opp(f,i),pairs(f,i))
 for (g,j),ls in J.items():
  if g.isupper():print((g,j),VV[g,j],ls)
