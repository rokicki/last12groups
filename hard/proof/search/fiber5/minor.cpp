#include <flint/fmpz.h>
#include <flint/fmpz_mat.h>
#include <stdint.h>
#include <vector>
#include <algorithm>
using namespace std;
// A stores pairs of coefficients in 1,w for w^2+w+1=0.
// Evaluate w=2 mod 7 to choose a minor. Then evaluate its norm over Z.
extern "C" int minor5(int d,const int16_t*A,const int *R,const int *C,char *out,int lim){
 const int n=6*d,m=30*d,r=5*d;
 vector<unsigned char> e(n*r),v(n),used(n,0); vector<int> rows,cols;
 static int inv[7]={0,1,4,5,2,3,6};
 for(int a=0;a<m&&int(rows.size())<r;a++){
  int i=R[a];for(int j=0;j<n;j++)v[j]=(A[2*(i*n+j)]+2*A[2*(i*n+j)+1]+700)%7;
  for(int b=0;b<int(rows.size());b++){
   auto p=&e[b*n];int k=7-v[cols[b]];
   if(k!=7)for(int j=0;j<n;j++)v[j]=(v[j]+k*p[j])%7;
  }
  int t=0;while(t<n&&!v[C[t]])t++;if(t==n)continue;
  int b=rows.size();rows.push_back(i); cols.push_back(C[t]);
  int k=inv[v[C[t]]];for(int j=0;j<n;j++)e[n*b+j]=v[j]*k%7;
 }
 if(int(rows.size())<r)return int(rows.size());
 fmpz_mat_t M; fmpz_t z;fmpz_mat_init(M,2*r,2*r); fmpz_init(z);
 for(int a=0;a<r;a++)for(int b=0;b<r;b++){
   auto p=A+2*(rows[a]*n+cols[b]);int x=p[0],y=p[1];
   fmpz_set_si(fmpz_mat_entry(M,a,b),x);
   fmpz_set_si(fmpz_mat_entry(M,a,r+b),-y);
   fmpz_set_si(fmpz_mat_entry(M,r+a,b),y);
   fmpz_set_si(fmpz_mat_entry(M,r+a,r+b),x-y);
 }
 fmpz_mat_det(z,M);
 if(fmpz_sizeinbase(z,10)+4>=lim){fmpz_clear(z); fmpz_mat_clear(M);return -1;}
 fmpz_get_str(out,10,z);fmpz_clear(z); fmpz_mat_clear(M);return r;
}
