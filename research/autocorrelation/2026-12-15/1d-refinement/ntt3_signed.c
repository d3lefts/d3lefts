/* Exact checker B for a C_1d signed step-function witness (AI-written, this project; shares no code
   with gmp_kron_signed.c). Raw little-endian int64 heights in (any sign), N = size/8.
   Computes c_k = sum_{i+j=k} w_i w_j modulo three NTT primes p_j = k_j 2^25 + 1 < 2^62 (primes and
   generators found separately in Python by Miller-Rabin and factoring k_j), with w_i reduced into
   [0,p). Garner gives the residue r_k = a1 + p1 t2 + p1 p2 t3 in [0, P), P = p1 p2 p3 > 2^185.
   Since |c_k| <= N * 2^110 < 2^135 < P/2, c_k = r_k if r_k < P/2, else r_k - P. Everything is done in
   192-bit unsigned limbs. Prints S, max |c_k| (decimal), its lag(s) and sign, and sum_k c_k mod p1
   against S^2 mod p1. Requires 2N <= 2^25 and |w_i| < 2^62. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef __int128 i128; typedef uint64_t u64;
static const u64 P[3]={4611686018326724609ULL,4611686018058289153ULL,4611686017554972673ULL};
static const u64 G[3]={3,5,5};
static u64 mm(u64 a,u64 b,u64 p){return (u64)((u128)a*b%p);}
static u64 pw(u64 a,u64 e,u64 p){u64 r=1;while(e){if(e&1)r=mm(r,a,p);a=mm(a,a,p);e>>=1;}return r;}
static void ntt(u64*a,long n,int inv,u64 p,u64 g){
  for(long i=1,j=0;i<n;i++){long b=n>>1;for(;j&b;b>>=1)j^=b;j^=b;if(i<j){u64 t=a[i];a[i]=a[j];a[j]=t;}}
  u64*tw=malloc(sizeof(u64)*(n/2));
  for(long len=2;len<=n;len<<=1){u64 w=pw(g,(p-1)/len,p); if(inv) w=pw(w,p-2,p);
    tw[0]=1; for(long k=1;k<len/2;k++) tw[k]=mm(tw[k-1],w,p);
    for(long i=0;i<n;i+=len) for(long k=0;k<len/2;k++){u64 u=a[i+k],v=mm(a[i+k+len/2],tw[k],p);
      a[i+k]=u+v>=p?u+v-p:u+v; a[i+k+len/2]=u>=v?u-v:u+p-v;}}
  free(tw);
  if(inv){u64 ni=pw((u64)n%p,p-2,p); for(long i=0;i<n;i++) a[i]=mm(a[i],ni,p);}
}
typedef struct{u64 l[3];} U;   /* unsigned 192-bit */
static U mul_small(U a,u64 m){U r; u128 c=0; for(int i=0;i<3;i++){c+=(u128)a.l[i]*m; r.l[i]=(u64)c; c>>=64;} return r;}
static U addu(U a,U b){U r; u128 c=0; for(int i=0;i<3;i++){c+=(u128)a.l[i]+b.l[i]; r.l[i]=(u64)c; c>>=64;} return r;}
static U subu(U a,U b){U r; u64 br=0; for(int i=0;i<3;i++){u128 t=(u128)a.l[i]-b.l[i]-br; r.l[i]=(u64)t; br=(t>>64)?1:0;} return r;}
static int cmpu(U a,U b){for(int i=2;i>=0;i--) if(a.l[i]!=b.l[i]) return a.l[i]>b.l[i]?1:-1; return 0;}
static void prd(U a){char b[80];int n=0; if(!a.l[0]&&!a.l[1]&&!a.l[2]){putchar('0');return;}
  while(a.l[0]||a.l[1]||a.l[2]){u128 r=0; for(int i=2;i>=0;i--){u128 cur=(r<<64)|a.l[i]; a.l[i]=(u64)(cur/10); r=cur%10;} b[n++]='0'+(int)r;}
  while(n) putchar(b[--n]);}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); fseek(f,0,SEEK_END); long N=ftell(f)/8; fseek(f,0,SEEK_SET);
  int64_t*w=malloc(N*8); if(fread(w,8,N,f)!=(size_t)N)return 2; fclose(f);
  long M=1; while(M<2*N)M<<=1; if(M>(1L<<25)){printf("too long\n");return 3;}
  i128 S=0; for(long i=0;i<N;i++){ if(w[i]>=((int64_t)1<<62)||w[i]<=-((int64_t)1<<62)) return 4; S+=w[i]; }
  u64*r[3];
  #pragma omp parallel for
  for(int j=0;j<3;j++){ r[j]=calloc(M,8); for(long i=0;i<N;i++){ int64_t x=w[i]%(int64_t)P[j]; r[j][i]=(u64)(x<0?x+(int64_t)P[j]:x); }
    ntt(r[j],M,0,P[j],G[j]); for(long i=0;i<M;i++) r[j][i]=mm(r[j][i],r[j][i],P[j]); ntt(r[j],M,1,P[j],G[j]); }
  U Pt={{P[0],0,0}}; Pt=mul_small(Pt,P[1]); Pt=mul_small(Pt,P[2]);
  U half=Pt; half.l[0]=(half.l[0]>>1)|(half.l[1]<<63); half.l[1]=(half.l[1]>>1)|(half.l[2]<<63); half.l[2]>>=1;
  u64 inv12=pw(P[0]%P[1],P[1]-2,P[1]), p12=mm(P[0]%P[2],P[1]%P[2],P[2]), inv123=pw(p12,P[2]-2,P[2]);
  U best={{0,0,0}}; long arg=-1,cnt=0; int bs=0; u64 tot=0;
  for(long k=0;k<2*N-1;k++){ u64 a1=r[0][k], a2=r[1][k], a3=r[2][k];
    u64 t2=mm((a2+P[1]-a1%P[1])%P[1],inv12,P[1]);
    u64 x=(a1%P[2] + mm(P[0]%P[2],t2%P[2],P[2]))%P[2];
    u64 t3=mm((a3+P[2]-x)%P[2],inv123,P[2]);
    U v={{t3,0,0}}; v=mul_small(v,P[1]); U t2u={{t2,0,0}}; v=addu(v,t2u); v=mul_small(v,P[0]); U a1u={{a1,0,0}}; v=addu(v,a1u);
    int sg=1; if(cmpu(v,half)>0){ v=subu(Pt,v); sg=-1; }
    int c=cmpu(v,best); if(c>0){best=v;arg=k;cnt=1;bs=sg;} else if(c==0)cnt++;
    tot=(tot+a1)%P[0]; }
  for(long k=2*N-1;k<M;k++) for(int j=0;j<3;j++) if(r[j][k]){printf("nonzero tail\n");return 5;}
  i128 Sm=S%(i128)P[0]; if(Sm<0) Sm+=P[0]; u64 s2=mm((u64)Sm,(u64)Sm,P[0]);
  printf("N %ld\nS ",N); { U s; i128 Sa=S<0?-S:S; s.l[0]=(u64)Sa; s.l[1]=(u64)((u128)Sa>>64); s.l[2]=0; if(S<0) putchar('-'); prd(s);}
  printf("\nmax_abs_c "); prd(best); printf("\nargmax %ld sign %+d attaining %ld\nsum_c==S^2 mod p1 %s\n",arg,bs,cnt,tot==s2?"yes":"NO");
  return 0; }
