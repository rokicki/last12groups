from checker import *
def run(k,c):
 edges=[i for i in range(10) if i not in (5,7)]
 M=[row+[c[x]] for x,row in enumerate(T)]+[c+['--']]
 print('turn',k)
 N=[pr.index(i) for i in range(10)]+[10]
 d=turn+[k]
 D={(i,i,0):0 for i in range(11)}
 for r in range(1,7):
  Z={}
  for (a,u,b),v in D.items():
   for m in range(11):
    if M[u][m]=='--':continue
    for z in range(11):
     if M[N[m]][N[z]]=='--':continue
     g=v+int(M[u][m][1])+int(M[N[m]][N[z]][0])
     t=(a,z,(b+d[u]-d[m])%6);Z[t]=min(Z.get(t,9999),g)
  D=Z
  print(2*r,[D.get((i,i,0),9999) for i in range(11)],min(D.values()))
run(2,'63 53 51 72 61 -- 52 -- 51 74'.split())
run(3,'36 16 15 47 34 -- 16 -- 25 45'.split())
