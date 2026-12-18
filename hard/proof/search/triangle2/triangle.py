def inv(w):return w.swapcase()[::-1]
def red(w,cyc=False):
 a=[]
 for i in w:
  if a and a[-1].lower()==i.lower():
   if i==a.pop():a.append(i.swapcase())
  else:a.append(i)
 if cyc:
  while len(a)>1 and a[0].lower()==a[-1].lower():
   i=a.pop(0)
   if i==a.pop():a.append(i.swapcase())
 return ''.join(a)
def norm(w):
 u=red(w,True)
 return min((v[j:]+v[:j] for v in (u,inv(u)) for j in range(len(v))),default='')
T='aba'
z=['a','b']
for i in range(2,7):z.append(red(inv(z[-1])+T+inv(z[-1])))
if __name__=='__main__':
 for i,a in enumerate(z[:6]):
  print(i,'r',a[:40],len(a),'cyc',red(a,True)[:50],'^3',len(norm(a*3)))
  print('R_shift',len(norm(a+T+'A'+inv(T))),norm(a+T+'A'+inv(T))[:80])
