#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <map>
#include <atomic>
#include <omp.h>
using namespace std;
constexpr int n=13, FULL=(1<<n)-1;
struct Col {array<uint16_t,3> m{};array<uint8_t,n> v{};};
vector<vector<uint8_t>> words(int n,bool norm){
 vector<vector<uint8_t>> out;int N=1;for(int i=0;i<n;i++)N*=3;
 for(int x=0;x<N;x++){int t=x,seen=0;vector<uint8_t>w(n);for(int i=n-1;i>=0;i--){w[i]=t%3;seen|=1<<w[i];t/=3;}if(seen!=7)continue;
  if(norm){int s=0;bool ok=true;for(int a:w)if(!(s>>a&1)){if(a!=popcount((unsigned)s))ok=false;s|=1<<a;}if(!ok)continue;}
  out.push_back(w);
 }return out;
}
bool compatible(const Col&a,const Col&b){for(int x=0;x<3;x++)for(int y=0;y<3;y++)if(!(a.m[x]&b.m[y]))return false;return true;}
// Sorted inside every equal previous-row group, not only consecutive groups.
bool canonical(const Col&c,const vector<int>&g){
 int last[243]; fill(last,last+243,-1);
 for(int i=0;i<n;i++){int x=c.v[i];if(x<last[g[i]])return false;last[g[i]]=x;}
 return true;
}
vector<int> refine(const vector<int>&g,const Col&c){vector<int>f(n);for(int i=0;i<n;i++)f[i]=3*g[i]+c.v[i];return f;}
int cover_partial(const vector<const Col*>& cs) {
 int masks[90],r=0; for(int i=0;i<(int)cs.size();i++)for(int j=i+1;j<(int)cs.size();j++)for(int x=0;x<3;x++)for(int y=0;y<3;y++) masks[r++]=cs[i]->m[x]&cs[j]->m[y];
 int rem=FULL,nc=0;while(rem){int best=0;for(int i=0;i<r;i++)if(popcount((unsigned)(rem&masks[i]))>popcount((unsigned)(rem&best)))best=masks[i];assert(rem&best);rem&=~best;nc++;}return nc;
}
int main(int argc,char**argv){
 int filter=argc>1?atoi(argv[1]):0;
 for(auto s:{array<int,3>{7,3,3},array<int,3>{6,4,3},array<int,3>{5,5,3},array<int,3>{5,4,4}}){
  int shape=100*s[0]+10*s[1]+s[2];if(filter && filter!=shape)continue;
  Col f{};int l=0;for(int i=0;i<3;i++)for(int k=0;k<s[i];k++){f.v[l]=i;f.m[i]|=1<<l;l++;}
  vector<int>g0(f.v.begin(),f.v.end());vector<Col>v;vector<int> canon;
  auto aa=words(s[0],false),bb=words(s[1],false),cc=words(s[2],true);
  for(auto&a:aa)for(auto&b:bb)for(auto&c:cc){
   Col x{};l=0;for(auto&z:{a,b,c})for(int k:z){x.v[l]=k;x.m[k]|=1<<l;l++;}
   if(canonical(x,g0))canon.push_back(v.size());
   v.push_back(x);
  }
  int N=v.size(),D=(N+63)/64;cerr<<"blocks "<<shape<<" candidates "<<N<<" canon "<<canon.size()<<endl;
  vector<vector<uint64_t>>adj(N,vector<uint64_t>(D));
  // Only write one row in each parallel iteration (avoids race on bitset words).
  uint64_t edges=0;
  #pragma omp parallel for reduction(+:edges) schedule(dynamic,16) num_threads(2)
  for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j && compatible(v[i],v[j])){adj[i][j/64]|=1ULL<<(j%64);edges++;}
  assert(edges%2==0);edges/=2;cerr<<"edges "<<edges<<endl;
  array<uint64_t,n+1>sing{},cov{},pack{};uint64_t total=0,prune3=0,prune4=0; atomic<int>bad{0};
  auto check=[&](int a,int b,int c,int d,auto& ls,auto&lc,auto&lp,uint64_t& lt){
   array<const Col*,5>cs{&f,&v[a],&v[b],&v[c],&v[d]};
   int rows[243]={0};for(int k=0;k<n;k++){int id=0;for(auto p:cs)id=3*id+p->v[k];if(rows[id]++)return;}
   int masks[90],r=0,sm=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int x=0;x<3;x++)for(int y=0;y<3;y++){
    int m=cs[i]->m[x]&cs[j]->m[y];assert(m);masks[r++]=m;if(has_single_bit((unsigned)m))sm|=m;
   }
   int ns=popcount((unsigned)sm);ls[ns]++;lt++;
   auto fail=[&](int type,int value){if(bad.exchange(type)==0){cerr<<"FAIL "<<type<<" "<<value<<" rows ";for(int k=0;k<n;k++){for(auto p:cs)cerr<<int(p->v[k]);cerr<<' ';}cerr<<endl;}};
   if(false && ns<10){
    int all=0;for(int m:masks)if(!(sm&m)&&popcount((unsigned)m)<=n)all|=m;
    // Always optimal to use all singleton cells. Max disjoint other masks on rest.
    int best=0;int dp[1<<n];fill(dp,dp+(1<<n),-100);dp[0]=0;
    for(int m:masks)if(!(sm&m))for(int k=FULL;k>=0;k--)if(!(k&m)&&dp[k]>=0)dp[k|m]=max(dp[k|m],dp[k]+1);
    best=*max_element(dp,dp+(1<<n));lp[ns+best]++;
    if(ns+best<10){fail(3,ns+best);return;}
   }
   int rem=FULL,cover=0;while(rem){int best=0;for(int m:masks)if(popcount((unsigned)(rem&m))>popcount((unsigned)(rem&best)))best=m;assert(rem&best);rem&=~best;cover++;}
   if(cover>=9){
    // Exact bounded DP when greedy fails. Can replace a cell by one containing it (not necessary here).
    int dp[1<<n];fill(dp,dp+(1<<n),n+1);dp[0]=0;
    for(int u=1;u<=FULL;u++){int z=u&-u;for(int m:masks)if(m&z)dp[u]=min(dp[u],1+dp[u&~m]);}
    cover=dp[FULL];if(cover>=9){fail(4,cover);return;}
   }
   lc[cover]++;
  };
  #pragma omp parallel num_threads(2)
  {
   array<uint64_t,n+1>ls{},lc{},lp{};uint64_t lt=0,p3=0,p4=0;
   #pragma omp for schedule(dynamic,1)
   for(int ai=0;ai<(int)canon.size();ai++){
    if(bad)continue;int a=canon[ai];auto g1=refine(g0,v[a]);uint64_t last=lt;
    for(int off=0;off<D&&!bad;off++){uint64_t t=adj[a][off];while(t&&!bad){int b=off*64+countr_zero(t);t&=t-1;if(!canonical(v[b],g1))continue;if(cover_partial({&f,&v[a],&v[b]})<=8){p3++;continue;}auto g2=refine(g1,v[b]);
     for(int o=0;o<D&&!bad;o++){uint64_t u=adj[a][o]&adj[b][o];while(u&&!bad){int c=o*64+countr_zero(u);u&=u-1;if(!canonical(v[c],g2))continue;if(cover_partial({&f,&v[a],&v[b],&v[c]})<=8){p4++;continue;}
      // no further canonical restriction needed on final column
      for(int d0=0;d0<D&&!bad;d0++){uint64_t w=adj[a][d0]&adj[b][d0]&adj[c][d0];while(w&&!bad){int d=d0*64+countr_zero(w);w&=w-1;check(a,b,c,d,ls,lc,lp,lt);}}
     }}
    }}
    #pragma omp critical
    cerr<<"done canon "<<ai<<" arrays "<<lt-last<<endl;
   }
   #pragma omp critical
   {for(int i=0;i<=n;i++){sing[i]+=ls[i];cov[i]+=lc[i];pack[i]+=lp[i];}total+=lt;prune3+=p3;prune4+=p4;}
  }
  if(bad)return bad;
  cout<<"DONE "<<shape<<" candidates "<<N<<" edges "<<edges<<" canonical "<<canon.size()<<" arrays "<<total<<" prefix prunes "<<prune3<<" "<<prune4<<" singleton ";for(int k=0;k<=n;k++)if(sing[k])cout<<k<<":"<<sing[k]<<" ";cout<<" packing ";for(int k=0;k<=n;k++)if(pack[k])cout<<k<<":"<<pack[k]<<" ";cout<<" cover ";for(int k=0;k<=n;k++)if(cov[k])cout<<k<<":"<<cov[k]<<" ";cout<<endl;
 }
}
