#include <vector>
#include <cstdint>
#include <cstdio>
#include <algorithm>
using namespace std;
extern "C" void generate(int N, uint16_t* mul, uint16_t* y, int* out) {
 vector<int> st(N,-1); vector<int> q(N,0);
 for(int k=0;k<N;k++){
  if(out[k])continue;
  int a=0,b=1;
  q[0]=0;st[0]=k;
  uint16_t *p[6];
  for(int i=0;i<6;i++)p[i]=mul+(long)N*y[i*N+k];
  while(a<b && b<N){
   int u=q[a++];
   for(auto r:p){
    int v=r[u];
    if(st[v]!=k)st[v]=k,q[b++]=v;
   }
  }
  for(int i=0;i<12;i++)out[y[i*N+k]]=b;
 }
}
extern "C" void tests(int n,int m,int l,int16_t *words,int N,uint16_t *mul,uint16_t *y,int *g,int* count,int* best){
 vector<int> r(12);
 for(int h=0;h<m;h++){
  for(int i=0;i<12;i++)r[i]=(int)y[((i+6)%12)*N+g[h]]*N;
  auto w=words;
  for(int j=0;j<n;j++){
   int t=0;
   for(int f=0;f<l;f++)t=mul[r[6+(*w++)]+t];
   if(!t){
    if(count[j]==0)best[j]=g[h];
    count[j]++;
   }
  }
 }
}
