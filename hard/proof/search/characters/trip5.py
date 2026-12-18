from itertools import combinations
def inv(w):return tuple(-j for j in reversed(w))
def free(w):
 a=[]
 for i in w:
  if a and a[-1]==-i:a.pop()
  else:a.append(i)
 return tuple(a)
def cyclic(w):
 w=free(w)
 while w and w[0]==-w[-1]:w=w[1:-1]
 return w
def choose(start):
 expr={0:()}
 for k,j in enumerate(start,1):expr[j]=(k,)
 equations=[(j+1,1+(j+3)%12,1+(j+6)%12,-1-(j+10)%12)for j in range(12)]
 unused=set(range(12));steps=[]
 def sub(w):return free(sum((expr[g-1] if g>0 else inv(expr[-1-g])for g in w),()))
 while len(expr)<12:
  opts=[]
  for j in sorted(unused):
   rel=equations[j];z=[k for k,g in enumerate(rel)if abs(g)-1 not in expr]
   if len(z)!=1:continue
   h=z[0];q=abs(rel[h])-1;w=rel[h+1:]+rel[:h]
   v=sub(inv(w) if rel[h]>0 else w)
   opts.append((len(v),j,q,v))
  if not opts:return
  _,j,q,v=min(opts);unused.remove(j);expr[q]=v;steps.append((j,q))
 W=tuple(cyclic(sub(equations[j]))for j in sorted(unused))
 assert all(not cyclic(sub(equations[i])) for i in set(range(12))-unused)
 return W,expr,steps
def show(w):return ''.join(' abcCBA'[i] for i in w)
if __name__=='__main__':
 L=[]
 for c in combinations(range(1,12),3):
  z=choose(c)
  if z:
   W,expr,steps=z
   L.append(((sum(map(len,W)),max(map(len,W))),c,W))
 for k,c,W in sorted(L)[:6]:
  print(k,c,list(map(show,W)))
 _,c,W=min(L)
 print(c,choose(c)[2],{k:show(v)for k,v in choose(c)[1].items()})
 with open('char5_d.txt','w')as f:
  print(3,file=f)
  for w in W:print(*w,file=f)
