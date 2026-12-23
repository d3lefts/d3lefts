#include <gmpxx.h>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <fstream>
#include <cassert>
using Z=mpz_class; using U=unsigned long;
Z down(const Z& x,const Z& y){assert(y>0);Z d;mpz_fdiv_q(d.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());return d;}
int main(int argc,char**argv){
 assert(argc==6);
 int nprimes=std::stoi(argv[2]);U E=std::stoul(argv[3]);
 const int primes[]={5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79};
 assert(nprimes>=14&&nprimes<=20);
 Z P=1,Q=6;for(int i=0;i<nprimes;i++){P*=primes[i]-2;Q*=primes[i];}
 const Z K("10000000000000000000000000"), prefix("18347006694410000000000000");
 const Z T[]={Z(argv[4]),Z(argv[5])};
 const Z mom[]={Z("8845932851606583870445087810664"),Z("787856580445094973890123224025552"),Z("70616429955273062262709840557248156")};
 const U epochs[]={10000000000000000ul,20000000000000000ul,100000000000000000ul,1000000000000000000ul,4000000000000000000ul,10000000000000000000ul};
 const U cum[]={10304195697298ul,19831847025792ul,90948839353159ul,808675888577436ul,3023463123235320ul,7237518093734545ul};
 Z joint[]={down(-K*(mom[1]-mom[0]),T[0]*T[0]),down(-K*(mom[2]-mom[1]),T[1]*T[1])};
 Z var[2],minm[2],maxm[2];U rc[2]={0,0},last=0,count=0,rows=0;
 std::ifstream f(argv[1]);assert(f);
 U a,h,n;std::string k,v;
 while(f>>k>>v>>a>>h>>n){
   assert(k=="twin_A007508:"&&v=="block"&&a==last&&h>0&&h%2==0&&a%2==0&&a<=epochs[5]-h);
   U b=a+h;last=b;count+=n;rows++;
   for(int j=0;j<6;j++)if(b==epochs[j])assert(count==cum[j]);
   if(a<epochs[2]){assert(b<=epochs[2]);continue;}
   int j=a>=epochs[3];assert(b<=(j?epochs[5]:epochs[3]));rc[j]++;
   if(!n)continue;
   const U m=n>E?n-E:0;
   const Z N(m), w=Q*N*N, d=2*P*n;
   Z l=d*a+w,r=d*b-w;assert(l<=r);
   minm[j]+=l;maxm[j]+=r;
   const Z x=d*T[j];
   const Z p=x<l?l:(x>r?r:x);
   // 2/y+2y/T^2 = 4/T + 2(y-T)^2/(yT^2).
   const Z Y=p-x;
   Z den=p*d*T[j]*T[j];
   joint[j]+=down(K*n*(4*p*d*T[j]+2*Y*Y),den);
   var[j]+=down(K*Q*Q*N*N*N,6*P*P*Z(b)*b*b);
 }
 assert(f.eof()&&last==epochs[5]&&rows==4000075&&rc[0]==360003&&rc[1]==3600004);
 for(int j=0;j<2;j++){Z s=P*(mom[j+1]-mom[j]);assert(minm[j]<=s&&s<=maxm[j]);}
 std::cout<<joint[0]+var[0]<<"\n"<<joint[1]+var[1]<<"\n"<<prefix+joint[0]+joint[1]+var[0]+var[1]<<"\n";
}
