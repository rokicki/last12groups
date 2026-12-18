from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check12 import *
import heapq
def mins(row):
 tab=[z+[r] for z,r in zip(TABLE,row)]+[row]
 nxt={i:j for f in FACES for i,j in zip(f,f[1:]+f[:1])};nxt[10]=10
 for start in [1,0]:
  d={(10,start):(0,[10])}
  out={}
  for length in range(1,13):
   new={}
   for (i,mode),(cost,path) in d.items():
    for j in range(11):
     entry=tab[i][j] if mode else tab[nxt[i]][nxt[j]]
     if entry=='--':continue
     g=cost+int(entry[mode]);p=path+[j]
     if j==10:
      out[mode]=min(out.get(mode,(99,[])),(g,p))
     key=(j,1-mode)
     new[key]=min(new.get(key,(99,[])),(g,p))
   d=new
  print(start,out)
mins('53 53 51 73 51 -- 13 -- 51 73 --'.split())

mins('44 44 42 64 42 -- 24 -- 42 64 --'.split())
