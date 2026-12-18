from itertools import product
pos=[0,1,2,3,0,2,3,1,2,3]
pr=[3,0,1,2,6,4,5,9,7,8]
turn=[0,0,-2,1,0,-2,1,0,-2,1]
budget=[3,3,1,5,1,4,1,0,1,5]
T=['-- 15 11 33 -- -- 13 -- 11 35',
'15 -- 11 33 11 -- 13 -- 11 35',
'11 11 -- 33 11 -- 11 -- -- 33',
'33 33 33 -- 51 -- -- -- 33 --',
'-- 11 11 51 -- -- 11 -- 11 51',
'-- -- -- -- -- -- -- 13 -- --',
'13 13 11 -- 11 -- -- -- 11 --',
'-- -- -- -- -- 13 -- -- -- --',
'11 11 -- 33 11 -- 11 -- -- 33',
'35 35 33 -- 51 -- -- -- 33 --']
T=[t.split() for t in T]
def valid(i,j):return pos[i]!=pos[j] and (i in (5,7))==(j in (5,7))
for i,j in product(range(10),repeat=2):
 assert T[i][j]==T[j][i]
 assert (T[i][j]!='--')==valid(i,j)
 if valid(i,j):assert sum(map(int,T[i][j]))<=budget[i]+budget[j]
def calc(n):
 # state i positive last arc, then share outgoing j, then negative corner j' adjacent negative i', positive k
 L={}
 for i in range(10):
  for j in range(10):
   if not valid(i,j):continue
   for k in range(10):
    if not valid(pr.index(j),pr.index(k)):continue
    a=L.setdefault(i,[])
    a.append((k,(turn[i]-turn[j])%6,int(T[i][j][1])+int(T[pr.index(j)][pr.index(k)][0])))
 D={(i,i,0):0 for i in range(10)}
 for r in range(n):
  Y={}
  for (a,u,b),v in D.items():
   for z,h,w in L[u]:
    t=(a,z,(b+h)%6);Y[t]=min(Y.get(t,9999),v+w)
  D=Y
  print(2*r+2,[D.get((i,i,0),9999) for i in range(10)],min(D.values()))
if __name__=='__main__':calc(6)
