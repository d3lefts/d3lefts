/* Exact checker A for a C_1d signed step-function witness (AI-written, this project).
   Input: raw little-endian int64 heights w_0..w_{N-1} (N = file size / 8), any signs, |w_i| < 2^55.
   Shift u_i = w_i + B, B = 2^55, so u_i in [0, 2^56). One GMP Kronecker squaring (192-bit slots,
   d_k < 2^136, no carries) gives d_k = sum_{i+j=k} u_i u_j. Then exactly
     c_k = d_k - 2B T_k - B^2 n_k,   T_k = sum_{i in I_k} w_i,  n_k = |I_k|,
   I_k = [max(0,k-N+1), min(k,N-1)], all in 192-bit two's complement (|c_k| < 2^136).
   Prints S, max |c_k| with its lag(s) and sign, min and max c_k, and checks
   sum_k c_k = S^2 and sum_k (-1)^k c_k = (sum_i (-1)^i w_i)^2. No floating point in the result.
   Optional argv[2]: writes g_k = (max|c| - |c_k|) as float64 (for search only, not certification). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef __int128 i128; typedef uint64_t u64;
typedef struct { int a; int s; u64 *d; } mpz_s; typedef mpz_s mpz_t[1];
void __gmpz_init(mpz_t); void __gmpz_mul(mpz_t, const mpz_t, const mpz_t);
void __gmpz_import(mpz_t, size_t, int, size_t, int, size_t, const void *);
void *__gmpz_export(void *, size_t *, int, size_t, int, size_t, const mpz_t);
void __gmpz_clear(mpz_t);
typedef struct { u64 l[3]; } z3;               /* two's complement mod 2^192 */
static z3 from_i128(i128 x){ z3 r; r.l[0]=(u64)x; r.l[1]=(u64)((u128)x>>64); r.l[2]= x<0? ~0ULL:0; return r; }
static z3 add(z3 a,z3 b){ z3 r; u128 s=(u128)a.l[0]+b.l[0]; r.l[0]=(u64)s; s=(s>>64)+a.l[1]+b.l[1]; r.l[1]=(u64)s; r.l[2]=(u64)(s>>64)+a.l[2]+b.l[2]; return r; }
static z3 neg(z3 a){ z3 r={{~a.l[0],~a.l[1],~a.l[2]}}; z3 one={{1,0,0}}; return add(r,one); }
static z3 sub(z3 a,z3 b){ return add(a,neg(b)); }
static z3 shl(z3 a,int s){ /* 0 < s < 128 */ z3 r; if(s>=64){ a.l[2]=a.l[1]; a.l[1]=a.l[0]; a.l[0]=0; s-=64; }
  if(!s) return a; r.l[2]=(a.l[2]<<s)|(a.l[1]>>(64-s)); r.l[1]=(a.l[1]<<s)|(a.l[0]>>(64-s)); r.l[0]=a.l[0]<<s; return r; }
static z3 from_u128(u128 x){ z3 r; r.l[0]=(u64)x; r.l[1]=(u64)(x>>64); r.l[2]=0; return r; }
static z3 sq(u128 x){ u64 x0=(u64)x, x1=(u64)(x>>64);
  return add(add(from_u128((u128)x0*x0), shl(from_u128((u128)x0*x1),65)), shl(shl(from_u128((u128)x1*x1),64),64)); }
static int isneg(z3 a){ return (int64_t)a.l[2]<0; }
static int ucmp(z3 a,z3 b){ for(int i=2;i>=0;i--) if(a.l[i]!=b.l[i]) return a.l[i]>b.l[i]?1:-1; return 0; }
static int scmp(z3 a,z3 b){ int na=isneg(a),nb=isneg(b); if(na!=nb) return na?-1:1; return ucmp(a,b); }
static void prdec(z3 a){ /* signed decimal */
  if(isneg(a)){ putchar('-'); a=neg(a); }
  char b[80]; int n=0; u64 w[3]={a.l[0],a.l[1],a.l[2]};
  if(!w[0]&&!w[1]&&!w[2]){ putchar('0'); return; }
  while(w[0]||w[1]||w[2]){ u128 r=0; for(int i=2;i>=0;i--){ u128 cur=(r<<64)|w[i]; w[i]=(u64)(cur/10); r=cur%10; } b[n++]='0'+(int)r; }
  while(n) putchar(b[--n]); }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); if(!f) return 1; fseek(f,0,SEEK_END); long nb=ftell(f); fseek(f,0,SEEK_SET);
  long N=nb/8; int64_t*w=malloc(nb); if(fread(w,8,N,f)!=(size_t)N) return 2; fclose(f);
  const int64_t B=(int64_t)1<<55; i128 S=0, A=0; long zeros=0; int64_t mn=0,mx=0;
  for(long i=0;i<N;i++){ if(w[i]>=B||w[i]<=-B){ printf("height out of range at %ld\n",i); return 3; }
    if(!w[i]) zeros++; if(w[i]>mx) mx=w[i]; if(w[i]<mn) mn=w[i]; S+=w[i]; A+= (i&1)? -(i128)w[i] : (i128)w[i]; }
  u64*buf=calloc(3*N,8); for(long i=0;i<N;i++) buf[3*i]=(u64)(w[i]+B);
  mpz_t a,p; __gmpz_init(a); __gmpz_init(p);
  __gmpz_import(a,3*N,-1,8,0,0,buf); free(buf);
  __gmpz_mul(p,a,a); __gmpz_clear(a);
  long K=2*N-1, L=3*K+3; u64*o=calloc(L,8); size_t cnt=0;
  __gmpz_export(o,&cnt,-1,8,0,0,p); __gmpz_clear(p);
  for(long j=3*K;j<(long)cnt;j++) if(o[j]){ printf("overflow slot\n"); return 5; }
  i128*pre=malloc(sizeof(i128)*(N+1)); pre[0]=0; for(long i=0;i<N;i++) pre[i+1]=pre[i]+w[i];
  z3 *c=malloc(sizeof(z3)*K);
  z3 best={{0,0,0}}, cmax, cmin, tot={{0,0,0}}, alt={{0,0,0}}; long arg=-1, nbest=0; int bsign=0;
  for(long k=0;k<K;k++){ long lo=k-N+1>0?k-N+1:0, hi=k<N-1?k:N-1; i128 T=pre[hi+1]-pre[lo]; long n=hi-lo+1;
    z3 d={{o[3*k],o[3*k+1],o[3*k+2]}};
    z3 ck=sub(sub(d,shl(from_i128(T),56)),shl(from_i128((i128)n),110));
    c[k]=ck; tot=add(tot,ck); alt= (k&1)? sub(alt,ck) : add(alt,ck);
    if(k==0){ cmax=ck; cmin=ck; } else { if(scmp(ck,cmax)>0) cmax=ck; if(scmp(ck,cmin)<0) cmin=ck; }
    z3 ab=isneg(ck)?neg(ck):ck; int cm=ucmp(ab,best);
    if(cm>0){ best=ab; arg=k; nbest=1; bsign=isneg(ck)?-1:1; } else if(cm==0) nbest++; }
  free(o);
  /* S^2 and A^2 mod 2^192 (|S|,|A| < 2^80 so exact) */
  i128 Sa=S<0?-S:S, Aa=A<0?-A:A; z3 S2=sq((u128)Sa), A2=sq((u128)Aa);
  int okS=!ucmp(tot,S2), okA=!ucmp(alt,A2);
  printf("N %ld zeros %ld min_w %lld max_w %lld\nS ",N,zeros,(long long)mn,(long long)mx); prdec(from_i128(S));
  printf("\nmax_abs_c "); prdec(best); printf("\nargmax %ld sign %+d attaining %ld\nmax_c ",arg,bsign,nbest); prdec(cmax);
  printf("\nmin_c "); prdec(cmin); printf("\nsum_c==S^2 %s\nalt_sum==A^2 %s\n",okS?"yes":"NO",okA?"yes":"NO");
  if(argc>2){ double*g=malloc(sizeof(double)*K); double sc=18446744073709551616.0;
    for(long k=0;k<K;k++){ z3 ab=isneg(c[k])?neg(c[k]):c[k]; z3 df=sub(best,ab);
      g[k]=((double)df.l[2]*sc+(double)df.l[1])*sc+(double)df.l[0]; }
    FILE*h=fopen(argv[2],"wb"); fwrite(g,8,K,h); fclose(h); free(g); }
  return (okS&&okA)?0:6; }
