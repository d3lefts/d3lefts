#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <array>
#include <gmpxx.h>
using U=uint64_t;using I=__uint128_t;using B=mpz_class;
constexpr U W=1ull<<60, R=1ull<<30;
U down(I x,unsigned b){return x>>b;}
U up(I x,unsigned b){return (x+((I(1)<<b)-1))>>b;}
B big(I x){return (B(U(x>>64))<<64)+U(x);}
struct Bin{U lo=UINT64_MAX,hi=0,w=0;};
int main(int argc,char**argv){
  assert(argc==2);
  std::ifstream units("units_gap.txt"),base("base_gap.txt"),c("const_gap.txt"),xfile(argv[1]);
  U G,n,elo,ehi,klo,khi;
  units>>G>>n;c>>elo>>ehi>>klo>>khi;
  assert(n==399 && G==(1ull<<18));
  unsigned cap=350000;
  std::vector<U> a(cap+1),b(cap+1);a[0]=W;unsigned ma=0;
  for(unsigned j=0;j<n;j++){
    U m;units>>m;assert(m>0); std::vector<std::pair<unsigned,U>> row(m);U sw=0; unsigned bmax=0;
    for(auto&[k,w]:row){units>>k>>w;sw+=w;bmax=std::max(bmax,k);}assert(sw<=W&&units);
    std::fill(b.begin(),b.end(),0);
    for(auto [k,w]:row)if(k<=cap){
      unsigned end=std::min(ma,cap-k);
      for(unsigned i=0;i<=end;i++)if(a[i])b[i+k]+=down(I(a[i])*w,60);
    }
    ma=std::min<unsigned>(cap,ma+bmax);a.swap(b);
  }
  std::vector<U> yl(cap+n+1),yh(cap+n+1);
  yl[0]=yh[0]=W;
  for(unsigned i=1;i<yl.size();i++){yl[i]=down(I(yl[i-1])*elo,60);yh[i]=up(I(yh[i-1])*ehi,60);}
  std::vector<U> yw(1),ylo,yhi;std::vector<I> ywl(1),ywh(1);
  for(unsigned i=0;i<=cap;i++)if(a[i]){
    U lo=down(yl[i+n],30),hi=up(yh[i],30);
    assert(lo<=hi);ylo.push_back(lo);yhi.push_back(hi);
    yw.push_back(yw.back()+a[i]);ywl.push_back(ywl.back()+I(a[i])*lo);ywh.push_back(ywh.back()+I(a[i])*hi);
  }
  assert(yw.back()<=W);
  U np,atomn,m; xfile>>np>>atomn;base>>m;
  std::vector<std::array<U,3>> P(m);
  std::vector<Bin> xs(1<<11);
  U mass=0;
  for(auto&[p,t,w]:P){base>>p>>t>>w;assert(p<t && t+p<=16380);mass+=w;}
  assert(base&&mass<=W);
  mass=0;
  for(U i=0;i<atomn;i++){
    U h,w;xfile>>h>>w;assert(h<=(1ull<<62));mass+=w;
    if(w==0)continue;
    auto& x=xs.at(h>>52); // X mesh 2^-10; file masses exact
    x.lo=std::min(x.lo,h);x.hi=std::max(x.hi,h);x.w+=w;
  }
  assert(xfile&&mass<=(1ull<<62));
  std::unordered_map<U,Bin> Z;
  for(auto [p,t,pw]:P)if(pw){
    for(auto x:xs)if(x.w){
      U nw=down(I(x.w)*pw,62);if(nw==0)continue;
      // Factor p+t <= 16380; multiplied by at most 6. Use Q64*k times
      // Q62*h, pre-round h*k rigorously to 50 bits before multiplying P.
      U kl=down(I(klo)*x.lo,76),kh=up(I(khi)*x.hi,76);
      U lo=down(I(kl)*(6*(p+t)-p),20),hi=up(I(kh)*(6*(p+t)-t),20);
      U key=((lo>>20)<<32)|(hi>>20);
      auto&z=Z[key]; z.lo=std::min(z.lo,lo);z.hi=std::max(z.hi,hi);z.w+=nw;
    }
  }
  B sum=0;unsigned zCount=0;
  const I q=I(R)*R;
  for(auto [key,z]:Z)if(z.w){
    auto threshold=[&](auto&&f){unsigned l=0,h=ylo.size();while(l<h){unsigned m=(l+h)/2;if(f(m))l=m+1;else h=m;}return l;};
    unsigned L=threshold([&](unsigned i){return I(z.hi)*yhi[i]>=3*q;});
    unsigned H=threshold([&](unsigned i){return I(z.lo)*ylo[i]>3*q;});
    unsigned M=threshold([&](unsigned i){return I(z.lo)*ylo[i]+I(z.hi)*yhi[i]>6*q;});
    if(L>=H)continue;M=std::min(H,std::max(L,M));zCount++;
    I g=3*q*(yw[M]-yw[L])-I(z.hi)*(ywh[M]-ywh[L])+
        I(z.lo)*(ywl[H]-ywl[M])-3*q*(yw[H]-yw[M]);
    sum+=big(g)*static_cast<unsigned long>(z.w);
  }
  // E probability is 4/15; the q673 subevent factor is 1/673.
  if(argc==2){
    std::ofstream out("bins.tsv");
    for(size_t i=0;i<ylo.size();i++)out<<"Y "<<ylo[i]<<" "<<yhi[i]<<" "<<(yw[i+1]-yw[i])<<"\n";
    for(auto [key,z]:Z)out<<"Z "<<z.lo<<" "<<z.hi<<" "<<z.w<<"\n";
  }
  std::cout<<sum<<"\n"<<(B(1)<<180)<<"\n";
  std::cerr<<"z_bins="<<zCount<<" y_bins="<<ylo.size()<<" y_mass="<<double(yw.back())/W<<"\n";
}
