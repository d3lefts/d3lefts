#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <map>
using namespace std;
using Col=array<unsigned char,12>;
int n=12;
vector<vector<unsigned char>> words(int n,bool norm){
 vector<vector<unsigned char>> out;int N=1;for(int i=0;i<n;i++)N*=3;
 for(int x=0;x<N;x++){int t=x,seen=0;vector<unsigned char>w(n);for(int i=n-1;i>=0;i--){w[i]=t%3;seen|=1<<w[i];t/=3;}if(seen!=7)continue;
  if(norm){int s=0;bool ok=true;for(int a:w)if(!(s>>a&1)){if(a!=popcount((unsigned)s))ok=false;s|=1<<a;}if(!ok)continue;}
  out.push_back(w);
 }return out;
}
int smask(const Col&a,const Col&b){int cnt[9]={0};for(int i=0;i<n;i++)cnt[3*a[i]+b[i]]++;for(int i=0;i<9;i++)if(!cnt[i])return -1;int m=0;for(int i=0;i<n;i++)if(cnt[3*a[i]+b[i]]==1)m|=1<<i;return m;}
int main(){
 for(auto s:{array<int,3>{6,3,3},array<int,3>{5,4,3},array<int,3>{4,4,4}}){
  Col f{};int l=0;for(int i=0;i<3;i++)for(int k=0;k<s[i];k++)f[l++]=i;
  vector<Col>v;vector<int> canon;vector<int> first;
  for(auto&a:words(s[0],false))for(auto&b:words(s[1],false))for(auto&c:words(s[2],true)){
   Col x{};l=0;for(auto&z:{a,b,c})for(int k:z)x[l++]=k;
   if(is_sorted(a.begin(),a.end())&&is_sorted(b.begin(),b.end()))canon.push_back(v.size());
   v.push_back(x);first.push_back(smask(f,x));assert(first.back()>=0);
  }
  int N=v.size(),D=(N+63)/64;cerr<<"blocks "<<s[0]<<s[1]<<s[2]<<" candidates "<<N<<" canon "<<canon.size()<<endl;
  vector<vector<uint64_t>>adj(N,vector<uint64_t>(D));vector<vector<uint16_t>>ms(N,vector<uint16_t>(N));
  uint64_t edges=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){int m=smask(v[i],v[j]);if(m>=0){adj[i][j/64]|=1ULL<<(j%64);adj[j][i/64]|=1ULL<<(i%64);ms[i][j]=ms[j][i]=m;edges++;}}
  cerr<<"edges "<<edges<<endl;
  map<int,uint64_t>sing;uint64_t total=0,bad=0;map<int,uint64_t> coverhist,packhist;
  for(int a:canon)for(int b=0;b<N;b++)if(adj[a][b/64]>>(b%64)&1){
   for(int off=b/64;off<D;off++){uint64_t t=adj[a][off]&adj[b][off];if(off==b/64)t&=(b%64==63?0:(~0ULL<<(b%64+1)));
    while(t){int c=off*64+countr_zero(t);t&=t-1;for(int od=c/64;od<D;od++){uint64_t u=adj[a][od]&adj[b][od]&adj[c][od];if(od==c/64)u&=(c%64==63?0:(~0ULL<<(c%64+1)));
     while(u){int d=od*64+countr_zero(u);u&=u-1;
      array<const Col*,5>cs{&f,&v[a],&v[b],&v[c],&v[d]};
      int rowseen[243]={0};bool dup=false;for(int k=0;k<n;k++){int id=0;for(auto p:cs)id=3*id+(*p)[k];if(rowseen[id]++)dup=true;}if(dup)continue;
      int sm=first[a]|first[b]|first[c]|first[d]|ms[a][b]|ms[a][c]|ms[a][d]|ms[b][c]|ms[b][d]|ms[c][d];sing[popcount((unsigned)sm)]++;total++;
      // exact max number disjoint boxes and min covering number
      if(popcount((unsigned)sm)<10){
       int masks[90],r=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int x=0;x<3;x++)for(int y=0;y<3;y++){
        int m=0;for(int k=0;k<n;k++)if((*cs[i])[k]==x&&(*cs[j])[k]==y)m|=1<<k;assert(m);masks[r++]=m;
       }
       array<int,4096>dp;dp.fill(-100);dp[0]=0;for(int m:masks)for(int k=(1<<n)-1;k>=0;k--)if(!(k&m)&&dp[k]>=0)dp[k|m]=max(dp[k|m],dp[k]+1);
       int pack=*max_element(dp.begin(),dp.end());packhist[pack]++;
       if(pack<10){bad++;cerr<<"pack obstruction "<<pack<<' ';for(int i=0;i<n;i++){for(auto p:cs)cerr<<int((*p)[i]);cerr<<' ';}cerr<<endl;return 3;}
      }
      // Simple greedy cover, only need a valid cover of at most 8.
      int masks[90],r=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int x=0;x<3;x++)for(int y=0;y<3;y++){int m=0;for(int k=0;k<n;k++)if((*cs[i])[k]==x&&(*cs[j])[k]==y)m|=1<<k;masks[r++]=m;}
      int rem=(1<<n)-1,cover=0;while(rem){int best=0;for(int m:masks)if(popcount((unsigned)(rem&m))>popcount((unsigned)(rem&best)))best=m;assert(rem&best);rem&=~best;cover++;}
      coverhist[cover]++;
      if(cover>=9){cerr<<"greedy failed "<<cover<<endl;return 4;}
     }
    }}
   }}
  assert(sing.empty() || sing.begin()->first>=11);
  assert(coverhist.empty() || coverhist.rbegin()->first<=8);
  cout<<"DONE "<<s[0]<<s[1]<<s[2]<<" candidates "<<N<<" edges "<<edges<<" arrays "<<total<<" singleton ";for(auto [k,v]:sing)cout<<k<<":"<<v<<" ";cout<<" packing ";for(auto [k,v]:packhist)cout<<k<<":"<<v<<" ";cout<<" greedy cover ";for(auto [k,v]:coverhist)cout<<k<<":"<<v<<" ";cout<<endl;
 }
}
