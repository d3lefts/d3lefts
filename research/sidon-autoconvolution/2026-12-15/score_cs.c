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
 if(argc<2||argc>3)return 1;
 const uint16_t endian=1;
 if(*(const char*)&endian!=1)return 2;
 FILE *f=fopen(argv[1],"rb");if(!f)return 3;
 if(fseek(f,0,SEEK_END))return 4;
 long l=ftell(f);if(l<=0||l%8||l>(1L<<30))return 5;
 rewind(f);size_t n=l/8; 
 uint64_t *w=malloc(n*8);
 U *a=calloc(n,sizeof(U)), *z=calloc(2*n-1,sizeof(U));
 if(!w||!a||!z||fread(w,8,n,f)!=n)return 6;
 fclose(f); U S=0,B=0;
 for(size_t i=0;i<n;i++){S+=w[i];a[i]=w[i];if((U)w[i]*w[i]>(~(U)0)-B)return 7; B+=(U)w[i]*w[i];}
 if(S==0||B==0)return 7;
 mpz_t A,Q,s,t;mpz_inits(A,Q,s,t,NULL);
 mpz_import(A,n,-1,16,-1,0,a);free(a);
 mpz_mul(Q,A,A);
 size_t used=0;
 if(mpz_sizeinbase(Q,2)>(2*n-1)*128)return 8;
 mpz_export(z,&used,-1,16,-1,0,Q);
 if(used>2*n-1)return 9;
 U peak=0;size_t k=0,ties=0;U sumlo=0,sumhi=0;
 for(size_t i=0;i<2*n-1;i++){
   if(z[i]>B)return 10;
   if((sumlo+=z[i])<z[i])sumhi++;
   if(z[i]>peak){peak=z[i];k=i;ties=1;}else if(z[i]==peak)ties++;
 }
 U check=0;
 for(size_t i=0;i<n;i++)if(k>=i && k-i<n)check+=(U)w[i]*w[k-i];
 if(check!=peak)return 11;
 mpz_import(s,1,-1,16,-1,0,&S);mpz_mul(s,s,s);
 U sums[2]={sumlo,sumhi};mpz_import(t,2,-1,16,-1,0,sums);
 if(mpz_cmp(s,t))return 12;
 printf("N=%zu S=",n);out(S);printf(" M=");out(peak);printf(" k=%zu ties=%zu\n",k,ties);
 if(argc==3){FILE *o=fopen(argv[2],"wb");if(!o||fwrite(z,16,2*n-1,o)!=2*n-1||fclose(o))return 13;}
 mpz_clears(A,Q,s,t,NULL);free(z);free(w);return 0;
}
