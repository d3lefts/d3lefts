#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef __int128 I;
int main(int ac,char **av){
 if(ac!=6)return 1;
 const uint64_t one=1;if(*(const char*)&one!=1)return 2;
 FILE *f=fopen(av[1],"rb"),*g=fopen(av[2],"wb");if(!f||!g)return 3;
 I a=strtoll(av[3],0,10),b=strtoll(av[4],0,10),D=strtoll(av[5],0,10);
 if(D<=0||fseek(f,0,SEEK_END))return 4;
 long len=ftell(f);if(len<=0||len%8||len>(1L<<30))return 5;
 rewind(f);size_t n=len/8;
 if(a<=-D||a>=D||a-b<=-D||a-b>=D||D>100000000000000000L)return 6;
 I H=D*n;
 static uint64_t p[1<<15],q[1<<16];size_t len0,j=0;
 while((len0=fread(p,8,1<<15,f))){
  for(size_t i=0;i<len0;i++,j++){
   I u=a*n-b*j;
   // Scale product via quotient and remainder to avoid worst-case overflow.
   I U=(u<0?-u:u); if(U && (I)p[i]>((((I)1<<126)-H)/U))return 10; I x=(I)p[i]*U;I v=(x+H/2)/H;if(u<0)v=-v;
   if((I)p[i]+v>INT64_MAX||(I)p[i]-v>INT64_MAX||(I)p[i]+v<0||(I)p[i]-v<0)return 7;
   q[2*i]=(I)p[i]+v;q[2*i+1]=(I)p[i]-v;
  }
  if(fwrite(q,8,2*len0,g)!=2*len0)return 8;
 }
 if(ferror(f)||j!=n||fclose(g))return 9;
}
