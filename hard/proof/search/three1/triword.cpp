#include <cstdint>
#include <vector>
#include <cassert>
using namespace std;
struct T{
  uint16_t* ptr[6];
  uint8_t *ok;
  T(int a,int n,uint16_t*m,uint16_t*y,uint8_t *allowed):ok(allowed) {
    for(int i=-3;i<3;i++)ptr[i+3]=m+long(n)*y[((i+12)%12)*n+a];
  }
};
extern "C" int candidates(int depth,int cap,int a,int n,uint16_t* m,uint16_t*y,uint8_t*z,int b,int n2,uint16_t*m2,uint16_t*y2,uint8_t*z2,int8_t*out){
 T P(a,n,m,y,z),Q(b,n2,m2,y2,z2);
 vector<int8_t> path(depth);
 int count=0;
 auto visit=[&](auto&&self,int goal,int k,int u,int v)->void{
   if(k==goal){
     if(P.ok[u]&&Q.ok[v]){
       int8_t *p=out+count*(depth+1);
       p[0]=goal;
       for(int i=0;i<goal;i++)p[i+1]=path[i];
       count++;
     }
     return;
   }
   for(int a=0;a<6;a++){
     if(k&&a-3==~path[k-1])continue;
     if(!k&&a!=2&&a!=3)continue; // rotate the three generator names
     path[k]=a-3;
     self(self,goal,k+1,P.ptr[a][u],Q.ptr[a][v]);
     if(count>=cap)return;
   }
 };
 for(int g=1;g<=depth&&count<cap;g++)visit(visit,g,0,0,0);
 return count;
}
