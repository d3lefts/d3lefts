// Independent enumeration. Work from the remaining demand vector.
// At a chosen cell decide ALL its needed incidences at once.
// Prune by a weighted deficit bounded by the best possible remaining row scores.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int n=243,m=90;
using Need=array<int,m>;
using Pool=bitset<n>;
array<vector<int>,n> cells;
array<Pool,m> points;
Need cost;
vector<int> taken;
int s,orbit;
void count(Pool p,Need d,int slots){
 if((int)p.count()<slots)return;
 int need=inner_product(d.begin(),d.end(),cost.begin(),0);
 int smallest=999,j=-1;
 for(int h=m-1;h>=0;h--)if(d[h]){
    int slack=(int)(p&points[h]).count()-d[h];
    if(slack<0)return;
    if(slack<smallest){smallest=slack;j=h;}
 }
 if(!slots){
    if(j<0){
      auto row=taken;sort(row.begin(),row.end());
      for(int v:row)cout<<v<<' ';
      cout<<-orbit<<'\n';
    }
    return;
 }
 if(j<0){
   for(int w=n-1;w>=0;--w)if(p[w]){
     p.reset(w);taken.push_back(w);count(p,d,slots-1);taken.pop_back();
   }
   return;
 }
 array<int,n> score={};
 int best=0;
 for(int w=0;w<n;w++)if(p[w]){
    for(int h:cells[w])if(d[h])score[w]+=cost[h];
    best=max(best,score[w]);
 }
 if(best*slots<need)return;
 for(int w=0;w<n;w++)if(p[w]&&score[w]+best*(slots-1)<need)p.reset(w);
 vector<int> hits;
 for(int w=n-1;w>=0;w--)if(p[w]&&points[j][w])hits.push_back(w);
 if((int)hits.size()<d[j])return;
 for(int a:hits){
    p.reset(a);Need r=d;
    for(int h:cells[a])if(r[h])r[h]--;
    taken.push_back(a);
    if(d[j]==1)count(p,r,slots-1);
    else if(slots>=2){
        auto pp=p;
        for(int b:hits)if(pp[b]){
            pp.reset(b);Need v=r;
            for(int h:cells[b])if(v[h])v[h]--;
            taken.push_back(b);count(pp,v,slots-2);taken.pop_back();
        }
    }
    taken.pop_back();
 }
}
int main(){
 int h=0;
 for(int a:{81,27,9,3,1})for(int b=a/3;b;b/=3){
   for(int v=0;v<n;v++){
      int k=h+3*((v/a)%3)+(v/b)%3;
      cells[v].push_back(k); points[k].set(v);
   }
   h+=9;
 }
 assert(h==m);
 while(cin>>s){ ++orbit;
    Need d; d.fill(2);Pool free;free.set();
    for(int a=0;a<s;a++){
        int v;cin>>v;free.reset(v);for(int k:cells[v])d[k]=0;
    }
    cost.fill(0);
    for(int k=0;k<m;k++)if(d[k])cin>>cost[k];
    count(free,d,17-s);
 }
}
