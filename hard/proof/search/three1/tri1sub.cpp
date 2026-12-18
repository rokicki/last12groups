#include <flint/fmpz_mat.h>
#include <flint/fmpz.h>
#include <vector>
#include <cassert>
#include <numeric>
#include <cstring>
using namespace std;
extern "C" void sub(int n,int l,int* P,int* w,char* out){
 vector<int> col(n*3,-1),gp(n);iota(gp.begin(),gp.end(),0);
 int d=0;
 for(int k=0;k<3;k++)for(int j=0;j<n;j++){
  int a=gp[j],b=gp[P[k*n+j]];
  if(a==b){col[k*n+j]=d++;continue;}
  for(int&v:gp)if(v==b)v=a;
 }
 assert(d==n*2+1);
 fmpz_mat_t A,H;fmpz_mat_init(A,3*n,d);fmpz_mat_init(H,3*n,d);
 for(int s=0;s<3;s++)for(int j=0;j<n;j++){
  int u=j;
  for(int t=0;t<l;t++){
   int z=w[t],v=z>=6;
   int k=((v?11-z:z)+s)%3;
   if(v)u=P[(11-k)*n+u];
   int c=col[k*n+u];
   if(c>=0){
    fmpz* a=fmpz_mat_entry(A,s*n+j,c);
    fmpz_add_si(a,a,v?-1:1);
   }
   if(!v)u=P[k*n+u];
  }
  assert(u==j);
 }
 fmpz_mat_hnf(H,A);
 fmpz_t prod;fmpz_init_set_ui(prod,1);
 for(int i=0;i<d;i++)fmpz_mul(prod,prod,fmpz_mat_entry(H,i,i));
 char* s=fmpz_get_str(NULL,10,prod);assert(strlen(s)<1999);
 strcpy(out,s);
 flint_free(s);fmpz_clear(prod);
 fmpz_mat_clear(A);fmpz_mat_clear(H);
}
