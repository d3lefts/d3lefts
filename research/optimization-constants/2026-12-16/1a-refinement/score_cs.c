/* Exact self-convolution of unsigned little-endian 64-bit heights.
 * A coefficient is at most max(w)*sum(w); prove carry-free before packing.
 */
#include <gmp.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <inttypes.h>
typedef unsigned __int128 U;
static void out(U a){char s[50];int c=0;do{s[c++]='0'+a%10;a/=10;}while(a);while(c)putchar(s[--c]);}
int main(int argc,char **argv){
 if(argc!=2)return 1;
 const uint16_t endian=1;
 if(*(const char*)&endian!=1)return 2;
 FILE *f=fopen(argv[1],"rb");if(!f)return 3;
 if(fseek(f,0,SEEK_END))return 4;
 long l=ftell(f);if(l<=0||l%8||l>(1L<<30))return 5;
 rewind(f);size_t n=l/8; 
 uint64_t *w=malloc(n*8);
 if(!w||fread(w,8,n,f)!=n)return 6;
 if(GMP_NUMB_BITS!=64 || sizeof(mp_limb_t)!=8) return 14;
 mpz_t A,Q,s,t;mpz_inits(A,Q,s,t,NULL);
 mp_limb_t *a=mpz_limbs_write(A,2*n);
 fclose(f); U S=0,B=0;
 for(size_t i=0;i<n;i++){S+=w[i];a[2*i]=w[i];a[2*i+1]=0;if((U)w[i]*w[i]>(~(U)0)-B)return 7; B+=(U)w[i]*w[i];}
 if(S==0||B==0)return 7;
 size_t active=2*n;while(active && !a[active-1]) --active;
 mpz_limbs_finish(A,active);
 mpz_mul(Q,A,A);mpz_clear(A);
 if(mpz_sizeinbase(Q,2)>(2*n-1)*128)return 8;
 size_t used=mpz_size(Q);const mp_limb_t *z=mpz_limbs_read(Q);
 U peak=0;size_t k=0,ties=0;U sumlo=0,sumhi=0;
 for(size_t i=0;i<2*n-1;i++){
   U zi=(2*i<used?(U)z[2*i]:0)+(2*i+1<used?(U)z[2*i+1]<<64:0);
   if(zi>B)return 10;
   if((sumlo+=zi)<zi)sumhi++;
   if(zi>peak){peak=zi;k=i;ties=1;}else if(zi==peak)ties++;
 }
 U check=0;
 for(size_t i=0;i<n;i++)if(k>=i && k-i<n)check+=(U)w[i]*w[k-i];
 if(check!=peak)return 11;
 mpz_import(s,1,-1,16,-1,0,&S);mpz_mul(s,s,s);
 U sums[2]={sumlo,sumhi};mpz_import(t,2,-1,16,-1,0,sums);
 if(mpz_cmp(s,t))return 12;
 printf("N=%zu S=",n);out(S);printf(" M=");out(peak);printf(" k=%zu ties=%zu\n",k,ties);
 mpz_clears(Q,s,t,NULL);free(w);return 0;
}
