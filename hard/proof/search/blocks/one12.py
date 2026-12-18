from check12free import *
import heapq
row=EXTRA.split()
tab=[line+[entry]for line,entry in zip(TABLE,row)]+[row]
n={i:j for f in FACES for i,j in zip(f,f[1:]+f[:1])};n[10]=10
turns=[1,1,-7,5,1,-7,5,1,-7,5,13]
def distances(a):
 todo=[(0,10,0,a,())]
 best={}
 goal={}
 while todo:
  v,i,g,s,path=heapq.heappop(todo)
  if (i,g,s) in best:continue
  best[i,g,s]=v
  for j in range(11):
   e=tab[i][j] if s else tab[n[i]][n[j]]
   if e=='--':continue
   w=v+int(e[s])
   if j==10:goal[g,s]=min(goal.get((g,s),(100,())),(w,path))
   r=(g+(2*s-1)*turns[j])%24
   heapq.heappush(todo,(w,j,r,1-s,path+(j,)))
 return goal
if __name__=='__main__':
 for a in [0,1]:
  goal=distances(a)
  for b in [0,1]:
   print('I' if not a else 'T','I' if not b else 'T')
   for d in range(6):
    v=(4*d if a==b else (2*a-1)*(13+4*d))%24
    print(d,v,goal[v,b])
