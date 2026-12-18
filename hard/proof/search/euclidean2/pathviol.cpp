#include <queue>
#include <vector>
#include <stdint.h>
#include <algorithm>
#include <utility>
using namespace std;
struct Edge{int dest, val, number, col;};
using Pair=pair<double,int>;
extern "C" int pathviol(int N, int P, int *mul, int L, int n, int *E, const double *w, double cap, int cover, int columns, int *rows, int *off, int maxe, int maxr){
  vector<vector<Edge>> adj(N*P);
  for(int i=0;i<n;i++)for(int j=0;j<P;j++){
    int *q=E+4*i;
    adj[P*q[0]+j].push_back({P*q[1]+mul[P*q[2]+j],q[3],i,0});
  }
  int J=N*P, T=J+ (L-1)*J;
  vector<double> dist(T,cap);vector<int> par(T,-1),arc(T,-1),old;
  vector<int> starts;for(int i=0;i<N;i++)starts.push_back(i);
  // any cycle rooted at its smallest state
  int k=0,j=0;off[0]=0;
  for(int a:starts){
    priority_queue<Pair,vector<Pair>,greater<Pair>> h; int start=J*(L-1)+P*a;
    h.emplace(0.0,start);dist[start]=0;old.push_back(start);
    int saved=0;
    while(!h.empty()){
      auto [c,u]=h.top();h.pop();if(dist[u]!=c)continue;
      int base=(u<J?0:(u/J-1)*J);
      for(auto &e:adj[u%J]){
        if(e.dest<P*a)continue;
        double d=c+max(w[e.val],0.0); if(d>=cap)continue;
        int v=base+e.dest;
        if(v==a*P && u<J){
          int mark=j;
          if(j>=maxe)return -1;
          rows[j++]=columns?e.val:e.number;
          for(int r=u;r!=start;r=par[r]){
            if(j>=maxe)return -1;
            rows[j++]=arc[r];
          }
          reverse(rows+mark,rows+j);
          off[++k]=j;
          if(k>=maxr)return k;
          if(++saved>=cover)break;
        }
        if(dist[v]<=d)continue;
        if(dist[v]==cap)old.push_back(v);
        dist[v]=d;par[v]=u;arc[v]=columns?e.val:e.number;h.emplace(d,v);
      }
      if(saved>=cover)break;
    }
    for(auto l:old)dist[l]=cap;
    old.clear();
  }
  return k;
}
