#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cstdlib>
using I=int64_t;
int main(int argc,char**argv){
 const int qs[]={5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79};
 int k=argc>1?std::atoi(argv[1]):6;int N=argc>2?std::atoi(argv[2]):14;assert(k>=1&&k<=7&&N>=14&&N<=20);
 I q=1,m=1;
 for(int j=0;j<k;j++){q*=qs[j];m*=qs[j]-2;}
 std::vector<unsigned char> w(q);
 I D=0, peak=0;
 for(int mask=0;mask<(1<<(N-k));mask++){
   I d=1,weight=1;
   for(int j=k;j<N;j++)if(mask>>(j-k)&1){d=(d*qs[j])%q;weight*=2;}
   std::fill(w.begin(),w.end(),1);
   for(int j=0;j<k;j++){
     I p=qs[j],a=(6*(d%p))%p;
     int r=1;while((a*r)%p!=1)++r;
     for(I i=r;i<q;i+=p)w[i]=0;
     for(I i=p-r;i<q;i+=p)w[i]=0;
   }
   I seen=0,lo=0,hi=0;
   for(I r=0;r<q;r++)if(w[r]){
     I before=seen*q-m*r;seen++;
     lo=std::min(lo,before);hi=std::max(hi,before+q);
   }
   assert(seen==m);
   D+=(hi-lo)*weight;peak=std::max(peak,hi-lo);
 }
 std::cout << k << " " << N << " " << q << " " << m << " " << D << " " << ((D+q-1)/q) << " " << peak << "\n";
}
