// Independent exact modular convolution. No floating point or packed-integer multiplication.
#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <cstdint>
#include <stdexcept>
using namespace std;
using i64=int64_t;
i64 power(i64 a,i64 e,i64 p){i64 r=1;for(;e;e>>=1,a=a*a%p)if(e&1)r=r*a%p;return r;}
void ntt(vector<i64>& a,bool inv,i64 p,i64 root){
 size_t n=a.size();
 for(size_t i=1,j=0;i<n;i++){
  size_t b=n>>1;for(;j&b;b>>=1)j^=b;j^=b;if(i<j)swap(a[i],a[j]);
 }
 for(size_t len=2;len<=n;len<<=1){
  i64 wlen=power(root,(p-1)/len,p);if(inv)wlen=power(wlen,p-2,p);
  for(size_t i=0;i<n;i+=len){i64 w=1;
   for(size_t j=0;j<len/2;j++){
    i64 u=a[i+j],v=a[i+j+len/2]*w%p;
    a[i+j]=u+v;if(a[i+j]>=p)a[i+j]-=p;
    a[i+j+len/2]=u-v;if(a[i+j+len/2]<0)a[i+j+len/2]+=p;
    w=w*wlen%p;
   }
  }
 }
 if(inv){i64 k=power(n,p-2,p);for(auto& x:a)x=x*k%p;}
}
int main(int argc,char**argv){
 if(argc!=3){cerr<<"usage: ntt_check heights_u70.txt modular_table.txt\n";return 2;}
 ifstream in(argv[1]);vector<string> raw;string s;while(in>>s)raw.push_back(s);
 size_t N=raw.size(),L=1;while(L<2*N-1)L<<=1;if(!N)return 3;
 vector<pair<i64,i64>> fields={{998244353,3},{1004535809,3},{469762049,3},{167772161,3},{754974721,11},{1224736769,3}};
 ofstream out(argv[2]);if(!out)return 4;
 for(auto [p,root]:fields){
  if((p-1)%L)throw runtime_error("Transform length does not divide p-1");
  vector<i64>a(L),b(L);i64 D=power(2,70,p);
  for(size_t i=0;i<N;i++){
   i64 v=0;for(char c:raw[i]){if(c<'0'||c>'9')throw runtime_error("Invalid height");v=(10*v+c-'0')%p;}
   a[i]=v;b[N-1-i]=(D-v+p)%p;
  }
  ntt(a,false,p,root);ntt(b,false,p,root);for(size_t i=0;i<L;i++)a[i]=a[i]*b[i]%p;ntt(a,true,p,root);
  out<<p<<" "<<root<<"\n0 ";for(size_t i=0;i<2*N-1;i++)out<<a[i]<<" ";out<<"0\n";
  cerr<<"computed modulus "<<p<<" across "<<(2*N+1)<<" shifts\n";
 }
}
