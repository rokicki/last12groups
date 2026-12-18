// Test images of a chain of involutions in a finite group.
// Input files give the right Cayley digraph and GAP's subgroup rewrite DAG.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <sstream>
#include <thread>
#include <atomic>
#include <vector>
#include <map>
using namespace std;
using id=uint16_t;
using num=uint64_t;
using vv=vector<int>;
using tup=array<id,8>;
using clock1=chrono::steady_clock;
double elapsed(clock1::time_point t){return chrono::duration<double>(clock1::now()-t).count();}
struct Group{
 int n;
 vector<id>M,inv,ivals;
 vector<char> isi;
 int W;vector<num> bits;
 vector<char> trans;
 bool pre(id x,id y)const{return x==y||trans[x];}
 vector<vector<pair<id,id>>> ok;
 id mul(id a,id b)const{return M[size_t(a)*n+b];}
 id thr(id a,id b,id c)const{return mul(mul(a,b),c);}
 Group(const string&file){
  ifstream f(file);int d;f>>n>>d;
  assert(f && n>=2 && n<65536 && d>0);
  M.resize(size_t(n)*n);inv.resize(n);isi.resize(n);ok.resize(n);
  vector<vector<id>> G(d,vector<id>(n));
  for(auto &g:G)for(auto&v:g){int j;f>>j;assert(f && 0<=j&&j<n);v=j;}
  iota(M.begin(),M.begin()+n,0);
  vector<id> q{0};vector<char>seen(n);seen[0]=1;
  for(size_t j=0;j<q.size();j++){
   id u=q[j];auto p=&M[size_t(u)*n];
   for(const auto&g:G){
    id v=g[u];auto r=&M[size_t(v)*n];
    if(!seen[v]){
     seen[v]=1;q.push_back(v);
     for(int k=0;k<n;k++)r[k]=g[p[k]];
    }
   }
  }
  assert(int(q.size())==n);
  // Row u stores k*u at column k. This is the opposite group, which is
  // canonically isomorphic to the target by inversion. Check every edge.
  for(int i=0;i<n;i++){
   auto row=&M[size_t(i)*n];
   auto v=find(row,row+n,0);assert(v!=row+n);inv[i]=v-row;
   assert(!mul(inv[i],i));
   if(inv[i]==i){ivals.push_back(i);isi[i]=1;}
  }
  for(int i=0;i<n;i++){
   assert(mul(i,0)==i&&mul(0,i)==i);
   for(const auto&g:G)for(int k=0;k<n;k++)assert(mul(g[i],k)==g[mul(i,k)]);
   for(auto v:ivals){id u=mul(i,v);if(isi[u])ok[i].emplace_back(v,u);}
  }
  W=(ivals.size()+63)/64;bits.resize(size_t(W)*n);
  for(int i=0;i<n;i++)for(int j=0;j<int(ivals.size());j++)
   if(isi[mul(i,ivals[j])])bits[size_t(i)*W+j/64]|=num(1)<<(j%64);
  // If the involutions commuting with x all commute with one another,
  // a minimum-distance noncommuting pair cannot have x strictly between.
  trans.resize(n);
  for(id x:ivals)if(x){
   bool good=true;
   for(auto [u,v]:ok[x])for(auto [w,y]:ok[x])if(!isi[mul(u,w)])good=false;
   trans[x]=good;
  }
 }
};
// A nontrivial map of the perfect group has nonabelian image. Of all
// pairs of noncommuting c_i,c_j in its bi-infinite sequence, take one
// at minimum distance. Precompose by a shift so this pair starts at 0.
bool endpoint(const Group&G,const tup&c,int d){
 if(!c[0])return false;
 if(d==0)return true;
 if(!G.isi[G.mul(c[0],c[1])])return true;
 int h=2;while(h<=d && G.isi[G.mul(c[0],c[h])])h++;
 if(d==7&&h==8)return false;
 if(h>d && G.pre(c[d],c[0]))return false;
 for(int a=max(1,d-h+1);a<d;a++)if(!G.isi[G.mul(c[d],c[a])])return false;
 return true;
}
struct Test{
 int k,m;
 vector<vv> defs,rel,quick;
 Test(int K,const string&file):k(K){
  ifstream f(file);int g;f>>g>>m;assert(f&&g==8&&m>=8);
  string s;getline(f,s);
  vector<vv> w(9);
  for(int i=1;i<=8;i++)w[i]={i};
  vector<pair<int,vv>> todo;
  for(int i=9;getline(f,s);i++){
   stringstream ss(s);vv v;int a;
   while(ss>>a){assert(a&&abs(a)<=(int)w.size()-1);v.push_back(a);}
   vv z;bool shortword=true;
   for(int c:v){
    const vv&sub=w[abs(c)];
    if(sub.size()>=30000){shortword=false;break;}
    for(int j=0;j<(int)sub.size();j++){
     int t=c<0?sub[sub.size()-1-j]:sub[j];
     if(z.size() && z.back()==t)z.pop_back();else z.push_back(t);
    }
   }
   if(i<=m){
    defs.push_back(v);
    if(!shortword)z.resize(30000);
    w.push_back(z);
   }else{
    rel.push_back(v);
    if(!shortword)continue;
    int b=0,e=z.size();while(b+1<e&&z[b]==z[e-1])b++,e--;
    if(e<=b||e-b>300)continue;
    vv h(z.begin()+b,z.begin()+e);
    todo.emplace_back(h.size(),h);
   }
  }
  assert(rel.size()==8+3*k*(k*k+3));
  sort(todo.begin(),todo.end());
  for(auto &item:todo){
   auto h=item.second;
   if(item.first<=2*k)continue;
   quick.push_back(h);
  }
 }
};
struct Stats{
 num nodes[9]={},tot=0,pass=0,good=0,classes=0;num fail[1000]={};
 void add(const Stats&s){
  for(int i=0;i<9;i++)nodes[i]+=s.nodes[i];
  tot+=s.tot;pass+=s.pass;good+=s.good;classes+=s.classes;
  for(int i=0;i<1000;i++)fail[i]+=s.fail[i];
 }
};
struct Search {
 const Group&G;const Test&Q;int k;Stats s;
 vector<id> val;
 vector<char> full;
 Search(const Group&g,const Test&q):G(g),Q(q),k(q.k),val(q.m+1){}
 id eval(const vv&w){
  id u=0;
  for(int j:w)u=G.mul(u,j<0?G.inv[val[-j]]:val[j]);
  return u;
 }
 void check(const tup&c,num count){
  s.tot++;
  for(int j=0;j<(int)Q.quick.size();j++){
   id u=0;for(int a:Q.quick[j])u=G.mul(u,c[a-1]);
   if(u){s.fail[j]++;return;}
  }
  s.pass++;
  copy(c.begin(),c.end(),val.begin()+1);
  for(int j=9;j<=Q.m;j++)val[j]=eval(Q.defs[j-9]);
  for(auto &w:Q.rel)if(eval(w))return;
  s.good+=count;s.classes++;
  if(k==4){
   static mutex mu;lock_guard<mutex> hold(mu);
   cout<<"NONTRIVIAL orbit "<<count;for(id i:c)cout<<" "<<i;cout<<endl;
  }
 }
 void step(int d,tup&c,tup&P,const vector<id>&stab,num count){
  s.nodes[d]++;
  if(d==8){check(c,count);return;}
  id h=0;
  if(d>=k-1)for(int i=d-k+1;i<d;i++)h=G.mul(h,c[i]);
  int col=d-k+1;
  bool second=col>=k-1;
  id h2=0;
  if(second)for(int i=col-k+1;i<col;i++)h2=G.mul(h2,P[i]);
  if(second && d>=6 && stab.size()==1 && k==4){
   id hh=G.mul(h2,h);
   const num* a=&G.bits[size_t(h)*G.W],*b=&G.bits[size_t(hh)*G.W];
   for(int j=0;j<G.W;j++){
    num r=a[j]&b[j];
    while(r){
     id v=G.ivals[64*j+__builtin_ctzll(r)];r&=r-1;
     c[d]=v;if(!endpoint(G,c,d))continue;
     P[col]=G.mul(h,v);
     step(d+1,c,P,stab,count);
    }
   }
   return;
  }
  for(auto [v,u]:G.ok[h]){
   if(second && !G.isi[G.mul(h2,u)])continue;
   c[d]=v;if(k==4&&!endpoint(G,c,d))continue;if(col>=0)P[col]=u;
   if(stab.size()<=1||!v){step(d+1,c,P,stab,count);continue;}
   vector<id> tmp;bool best=true;
   for(id a:stab){
    id z=G.thr(a,v,G.inv[a]);
    if(z<v){best=false;break;}
    if(z==v)tmp.push_back(a);
   }
   if(!best)continue;
   assert(!tmp.empty()&&stab.size()%tmp.size()==0);
   step(d+1,c,P,tmp,count*(stab.size()/tmp.size()));
  }
 }
};
int main(int argc,char**argv){
 assert(argc>=4);int k=atoi(argv[1]),nt=atoi(argv[2]);
 Test Q(k,"dsl2_k"+to_string(k)+".txt");
 for(int g=3;g<argc;g++){
  auto start=clock1::now();Group G(string(argv[g])+".grp");
  cout<<"start "<<argv[g]<<" k "<<k<<" size "<<G.n<<" invol "<<G.ivals.size()<<" quick "<<Q.quick.size()<<" prep "<<elapsed(start)<<endl;
  vector<id> base(G.n);iota(base.begin(),base.end(),0);
  vector<pair<tup,vector<id>>> work;
  auto initial=[&](auto &self,tup c,int j,const vector<id>&stab)->void{
   if(j==3){work.emplace_back(c,stab);return;}
   id h=0;if(j>=k-1)for(int i=j-k+1;i<j;i++)h=G.mul(h,c[i]);
   for(auto [v,u]:G.ok[h]){
    vector<id> tmp;bool best=true;
    for(id a:stab){id z=G.thr(a,v,G.inv[a]);if(z<v){best=false;break;}if(z==v)tmp.push_back(a);}
    if(!best)continue;
    assert(!tmp.empty());c[j]=v;if(k==4&&!endpoint(G,c,j))continue;self(self,c,j+1,tmp);
   }
  };
  initial(initial,tup{},0,base);
  int parts=1,part=0;
  if(getenv("DPARTS"))parts=atoi(getenv("DPARTS"));
  if(getenv("DPART"))part=atoi(getenv("DPART"));
  assert(parts>0&&part>=0&&part<parts);
  cout<<"seeds "<<work.size()<<" part "<<part<<"/"<<parts<<endl;
  vector<thread> pool;Stats total;mutex mu;atomic<size_t> next(0);
  for(int i=0;i<nt;i++)pool.emplace_back([&]{
   Search R(G,Q);
   while(1){
    size_t t=(next++)*parts+part;if(t>=work.size())break;
    auto&[c,S]=work[t];tup P{};
    for(int j=k-1;j<3;j++)for(int h=j-k+1;h<=j;h++)P[j-k+1]=G.mul(P[j-k+1],c[h]);
    if(k==2 && !G.isi[G.mul(P[0],P[1])])continue;
    R.step(3,c,P,S,G.n/S.size());
   }
   lock_guard<mutex> lock(mu);total.add(R.s);
  });
  for(auto& t:pool)t.join();
  cout<<argv[g]<<" k "<<k<<" visited";for(int j=3;j<=8;j++)cout<<" "<<total.nodes[j];
  cout<<" after_quick "<<total.pass<<(k==4?" noncommuting_representatives ":" maps ")<<total.good<<" orbits "<<total.classes<<" elapsed "<<elapsed(start)<<endl;
  cout<<"cuts";for(int j=0;j<(int)Q.quick.size();j++)if(total.fail[j])cout<<" "<<j<<"="<<total.fail[j];cout<<endl;
 }
}
