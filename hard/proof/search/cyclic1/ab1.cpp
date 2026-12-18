#include <flint/fmpz_mat.h>
#include <flint/fmpz.h>
#include <vector>
#include <string>
#include <sstream>
#include <iostream>
#include <thread>
#include <atomic>
#include <cassert>
using namespace std;
string process(const vector<int>&r){
 // Edge (g,j) goes from j to j + 11^g mod 19.
 // Kill the 18 tree edges (0,0),...,(0,17).
 int shift[]={1,11,7,1,11,7};
 fmpz_mat_t A,H;
 fmpz_mat_init(A,114,96);fmpz_mat_init(H,114,96);
 for(int s=0;s<6;s++)for(int j=0;j<19;j++){
  int u=j;
  for(int c:r){
   int k=((c<0?~c:c)+s)%6;
   if(c<0)u=(u+19-shift[k])%19;
   int col=k*19+u-18;
   if(col>=0){
    fmpz* z=fmpz_mat_entry(A,s*19+j,col);
    fmpz_add_si(z,z,c<0?-1:1);
   }
   if(c>=0)u=(u+shift[k])%19;
  }
  assert(u==j);
 }
 fmpz_mat_hnf(H,A);
 fmpz_t prod;fmpz_init_set_ui(prod,1);
 for(int i=0;i<96;i++)fmpz_mul(prod,prod,fmpz_mat_entry(H,i,i));
 char* s=fmpz_get_str(NULL,10,prod);
 string out(s);
 flint_free(s);fmpz_clear(prod);
 fmpz_mat_clear(A);fmpz_mat_clear(H);
 return out;
}
int main(int argc,char**argv){
 int L=atoi(argv[1]),workers=atoi(argv[2]);string line;
 vector<vector<int>> rows;
 while(getline(cin,line)){
  if(line.empty())continue;
  stringstream ss(line);vector<int> r(L);for(int&x:r)ss>>x;
  rows.push_back(r);
 }
 vector<string> ans(rows.size());atomic<int> id(0);
 vector<thread> pool;
 for(int i=0;i<workers;i++)pool.emplace_back([&]{
   while(true){
    int k=id++;if(k>=(int)rows.size())break;
    ans[k]=process(rows[k]);
   }
   flint_cleanup();
 });
 for(auto& t:pool)t.join();
 for(int j=0;j<(int)ans.size();j++)cout<<j<<" "<<ans[j]<<'\n';
}
