#include <thread>
#include <vector>
#include <utility>
#include <algorithm>
#include <iostream>
#include <string>
#include <sstream>
#include <atomic>
#include <set>
#include <mutex>
using namespace std;
struct M{int a,b,c,d;};
M mult(M X,M Y,int p){return {(X.a*Y.a+X.b*Y.c)%p,(X.a*Y.b+X.b*Y.d)%p,(X.c*Y.a+X.d*Y.c)%p,(X.c*Y.b+X.d*Y.d)%p};}
int main(int argc,char**argv){
 int maxp=atoi(argv[1]),nt=atoi(argv[2]);
 vector<int> primes;
 for(int p=5;p<=maxp;p+=2){
  bool ok=true;for(int j=3;j*j<=p;j+=2)if(!(p%j)){ok=false;break;}
  if(ok)primes.push_back(p);
 }
 vector<vector<int>> R;
 string s;
 while(getline(cin,s)){
  stringstream ss(s);int j;vector<int> w;while(ss>>j)w.push_back(j);
  R.push_back(w);
 }
 atomic<int> next(0); mutex mu;
 vector<thread> threads;
 for(int it=0;it<nt;it++)threads.emplace_back([&]{
  while(1){
   int idx=next++;if(idx>=primes.size())break;
   int p=primes[idx];
   for(int t=2;t<p;t++){
    int tk[7]={1};
    for(int i=1;i<=6;i++)tk[i]=tk[i-1]*t%p;
    if(tk[3]!=1||tk[5]<t)continue;
    vector<int> seen(R.size(),0);int count=0;
    for(int i=0;i<p;i++)for(int j=0;j<p;j++){
     int c=(i*j+p-1)%p;if(!c)continue;
     M g[12];
     for(int k=0;k<6;k++){
      int u=tk[k],v=c*tk[6-k]%p;g[k+6]={i,u,v,j};g[5-k]={j,p-u,p-v,i};
     }
     for(int k=0;k<(int)R.size();k++){
      if(seen[k])continue;
      M m={1,0,0,1};
      for(int l:R[k])m=mult(m,g[l+6],p);
      if(m.b==0&&m.c==0&&m.a==m.d){
       M z={1,0,0,1};int o=0;
       do{z=mult(z,g[6],p);o++;}while(z.b||z.c||z.a!=z.d);
       if(o==19||o==11)continue;
       seen[k]=1;count++;
       lock_guard<mutex> hold(mu);cout<<k<<" "<<p<<" "<<t<<" "<<i<<" "<<j<<" "<<o<<endl;
      }
     }
     if(count==R.size())goto done;
    }
    done:;
   }
  }
 });
 for(auto& th:threads)th.join();
}
