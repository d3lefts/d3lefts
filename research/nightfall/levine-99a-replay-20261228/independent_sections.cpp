// Independently recalculate each 3D orbit's score and every proposed
// exclusion witness, and verify orbit coverage by the orbit-stabilizer count.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Word=array<int,14>;
using ll=long long;
int dot(int a,int b){return __builtin_popcount(unsigned(a&b))&1;}
int main(int argc,char**argv){
 assert(argc==2);
 // Enumerate GL(3,2) from ordered bases, with all row translations and global reversal.
 vector<Word> action;
 for(int a=1;a<8;a++)for(int b=1;b<8;b++)if(a!=b)
 for(int c=1;c<8;c++)if(c!=a&&c!=b&&c!=(a^b))
 for(int t=0;t<8;t++)for(int phase=0;phase<2;phase++){
  Word p{};
  for(int z=1;z<8;z++){
   int q=((z&1)?a:0)^((z&2)?b:0)^((z&4)?c:0);
   for(int u=0;u<2;u++)p[2*(z-1)+u]=2*(q-1)+(u^dot(z,t)^phase);
  }
  action.push_back(p);
 }
 assert(action.size()==2688);
 assert(set<Word>(action.begin(),action.end()).size()==action.size());
 ifstream in(argv[1]); string s; set<string> seen;
 ll mass=0,kept=0,small=0,excluded=0,score=0;int high=0;
 while(in>>s){
  assert(s.size()==14&&seen.insert(s).second);
  Word w{};int m=0,stabil=0;
  for(int i=0;i<14;i++){w[i]=s[i]-'a';assert(0<=w[i]&&w[i]<=m);if(w[i]==m)m++;}
  for(int i=0;i<14;i+=2)assert(w[i]!=w[i+1]);
  for(auto&p:action){
   Word v{};int ren[14];fill(ren,ren+14,-1);int nxt=0;
   for(int i=0;i<14;i++){int a=w[p[i]];if(ren[a]<0)ren[a]=nxt++;v[i]=ren[a];}
   assert(!(v<w));stabil+=(v==w);
  }
  assert(stabil&&2688%stabil==0);mass+=2688/stabil;
  int kind;assert(in>>kind);array<int,8> coeff,weights{};
  coeff.fill(1);ll target=0;
  if(kind==-1){assert(in>>target);kept++;}
  else if(kind==0)small++;
  else{assert(kind>=0);weights[1]=kind;for(int i=2;i<8;i++){assert(in>>weights[i]);assert(weights[i]>=0);}excluded++;}
  // Compute row dot-products using signed colours, not the published Gray traversal.
  int row[8][7];for(int r=0;r<8;r++)for(int i=1;i<8;i++)row[r][i-1]=dot(i,r)?-1:1;
  ll ordinary=0,weighted=0;int n=1<<m;
  for(int y=0;y<n;y++){
   int d[7];for(int i=0;i<7;i++)d[i]=2*(((y>>w[2*i])&1)-((y>>w[2*i+1])&1));
   int best=-100000000,bestweighted=-100000000;
   for(int r=0;r<8;r++){
    int v=0,u=0;for(int i=0;i<7;i++){
     int val=d[i]*row[r][i];v+=val;
     if(kind>0){int k=0;for(int j=1;j<8;j++)k+=dot(i+1,j)*weights[j];u+=k*val;}
    }
    best=max(best,v);bestweighted=max(bestweighted,u);
   }
   ordinary+=best;weighted+=bestweighted;
  }
  assert(ordinary*4<=25LL*n);assert(ordinary*8192%n==0);high=max(high,int(ordinary*8192/n));
  if(kind==-1)assert(ordinary*8192==target*n);
  else if(kind==0)assert(ordinary*5<=28LL*n);
  else assert(weighted*5<=16LL*n*accumulate(weights.begin(),weights.end(),0));
 }
 // Count legal set partitions by inclusion-exclusion of equal endpoints:
 // sum_{j=0}^7 (-1)^j choose(7,j) Bell(14-j).
 ll S[15][15]{};S[0][0]=1;
 for(int i=1;i<=14;i++)for(int j=1;j<=i;j++)S[i][j]=S[i-1][j-1]+j*S[i-1][j];
 ll choose=1,legal=0;
 for(int j=0;j<=7;j++){ll bell=accumulate(S[14-j],S[14-j]+15,0LL);legal+=(j&1?-1:1)*choose*bell;if(j<7)choose=choose*(7-j)/(j+1);}
 assert(mass==legal);assert(kept==6462&&small==19938&&excluded==929&&high==51200);
 cout<<"distinct canonical orbits "<<seen.size()<<" legal partitions "<<legal<<" max section "<<high<<"/8192\n";
 cout<<"small "<<small<<" independently verified weighted exclusions "<<excluded<<" surviving "<<kept<<"\nPASS\n";
}
