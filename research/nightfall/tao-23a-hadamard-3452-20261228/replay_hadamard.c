#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <inttypes.h>
int main(int argc,char**argv){
 if(argc!=3)return 2;int n=atoi(argv[1]);if(n<4||n%4)return 2;
 size_t nb=(n+7)/8,nw=(nb+7)/8;
 uint64_t* rows=calloc((size_t)n*nw,sizeof(uint64_t));if(!rows)return 2;
 FILE*f=fopen(argv[2],"rb");if(!f)return 2;
 for(int i=0;i<n;i++)if(fread(rows+(size_t)i*nw,1,nb,f)!=nb)return 2;
 if(fgetc(f)!=EOF)return 2;fclose(f);
 if(n%8){unsigned char m=(1u<<(8-n%8))-1;for(int i=0;i<n;i++)if(((unsigned char*)(rows+(size_t)i*nw))[nb-1]&m)return 2;}
 uint64_t pairs=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  unsigned diff=0;const uint64_t*a=rows+(size_t)i*nw,*b=rows+(size_t)j*nw;
  for(size_t k=0;k<nw;k++)diff+=(unsigned)__builtin_popcountll(a[k]^b[k]);
  if(diff!=n/2){fprintf(stderr,"FAIL n=%d rows=%d,%d diff=%u\n",n,i,j,diff);return 1;}pairs++;
 }
 fprintf(stdout,"VERIFIED %d %"PRIu64" row pairs\n",n,pairs);free(rows);return 0;
}
