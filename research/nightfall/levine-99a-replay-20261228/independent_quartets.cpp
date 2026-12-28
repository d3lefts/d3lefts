// Exhaustive direct enumeration of Table 2; no published generator imported.
// Fix three distinguished coordinates and introduce new labels in order.
#include <array>
#include <cassert>
#include <algorithm>
#include <iostream>
using namespace std;
array<int,8> p;
array<long long,5> counts{}; // A,E,B,C,R
int chi(int a,int b){return 1-2*(__builtin_popcount((unsigned)(a&b))&1);}
void score(int m){
 int n=1<<m,sum=0,g[3]={};bool st=true;int signbits[3]={};
 for(int y=0;y<n;y++){
  int head[3]={2*((y>>0)&1)-1,2*((y>>1)&1)-1,2*((y>>2)&1)-1};
  bool mono=head[0]==head[1]&&head[1]==head[2];
  int val[4]={};
  for(int r=0;r<4;r++)for(int t=0;t<4;t++)
    val[r]+=2*(((y>>p[2*t])&1)-((y>>p[2*t+1])&1))*chi(r,t);
  if(mono){int ma=0;for(int v:val)ma=max(ma,abs(v));sum+=ma;continue;}
  int d=-1;for(int j=0;j<3;j++)if(head[j]==1&&head[(j+1)%3]==-1){assert(d<0);d=j;}
  assert(d>=0);
  int base=abs(val[d]);sum+=base;
  if(val[d]==0)st=false;
  else signbits[d]|=val[d]>0?1:2;
  for(int r=0;r<4;r++){
    if(r==d)continue;
    int k=(r==3)?2:(head[r]==head[(r+1)%3]?0:1);
    g[k]=max(g[k],abs(val[r])-base);
  }
 }
 for(auto v:signbits)if(v==3)st=false;
 int type=4;
 if(4*sum==13*n)type=st?0:1;
 else if(8*sum==25*n)type=2;
 else if(16*sum==49*n)type=3;
 ++counts[type];
 // Units 1/480. At each of the four vertices of u+v+z<=1/10.
 int rhs[5][4]={{0,0,-12,0},{0,-24,-24,0},{60,36,36,60},{90,66,66,18},{48,72,72,48}};
 long long base=1560LL*n-480LL*sum;
 int penalty[4]={0,6*g[0],3*g[1],18*g[2]};
 for(int v=0;v<4;v++)assert(base-1LL*n*penalty[v]>=1LL*n*rhs[type][v]);
}
void rec(int k,int m){
 if(k==8){score(m);return;}
 for(int x=0;x<=m;x++){
  if(k%2&&p[k-1]==x)continue;
  p[k]=x;rec(k+1,max(m,x+1));
 }
}
int main(){
 rec(0,3);
 assert((counts==array<long long,5>{56,168,576,24,184457}));
 for(int i=0;i<5;i++)cout<<"AEBC R"[i==4?5:i]<<' '<<counts[i]<<"\n";
 cout<<"185281 distinct labelled quartet patterns, every signed coloring, all four exact simplex vertices PASS\n";
}
