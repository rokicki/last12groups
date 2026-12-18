#include <flint/nmod_mat.h>
#include <cstdint>

extern "C" int64_t rank1(int r, int c, const int64_t *X, int64_t p, int det) {
    nmod_mat_t M;
    nmod_mat_init(M,r,c,p);
    for(int i=0;i<r;i++)
        for(int j=0;j<c;j++)nmod_mat_entry(M,i,j)=X[i*c+j];
    int64_t a=det ? nmod_mat_det(M) : nmod_mat_rank(M);
    nmod_mat_clear(M);
    return a;
}

#include <flint/fmpz.h>
#include <flint/fmpz_mat.h>
extern "C" int integer_det(int n, const char **X, char *out, int cap) {
    fmpz_mat_t M;fmpz_mat_init(M,n,n);
    fmpz_t d;fmpz_init(d);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(fmpz_set_str(fmpz_mat_entry(M,i,j),X[n*i+j],10))return 0;
    fmpz_mat_det(d,M);
    if(fmpz_sizeinbase(d,10)+3>cap)return 0;
    fmpz_get_str(out,10,d);
    fmpz_clear(d);fmpz_mat_clear(M);
    return 1;
}
