// Independent reconstruction from the definitions and the two published inputs.
// GNU C++17. No author enumeration, exception list, path codes or solver.
#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <cstdint>
using namespace std;
using B=uint32_t;
B bit(int i){return B(1)<<i;}
int low(B x){return __builtin_ctz(x);}
int countb(B x){return __builtin_popcount(x);}
void require(bool x){if(!x)throw runtime_error("invariant violated");}
// Construct every division of the positions into pairs as an edge mask.
// A valid coloring contains such a mask or its complement does.
using U=uint64_t;
vector<U> pairs;
void listpairs(B left,U val){
 if(!left){pairs.push_back(val);return;}
 int i=low(left);left^=bit(i);
 for(B b=left;b;b&=b-1){
  int j=low(b);
  listpairs(left^bit(j),val|(1ULL<<(j*(j-1)/2+i)));
 }
}
struct Arc{int v;U mask;};
using Order=array<B,31>; // above[i] = positions known to have larger values
struct Job{
 int k,n,w,L,verts; vector<vector<Arc>> edges;vector<int> depth,deg;
 vector<U> path;
 unsigned long long visited=0,direct=0,indirect=0,quad=0;
 int id(const int *p){
  int v=0;
  for(int i=0;i<w-1;i++){int b=0;for(int j=i+1;j<w-1;j++)b+=p[j]<p[i]; v=v*(w-1-i)+b;}
  return v;
 }
 void make(){
  verts=1;for(int i=2;i<w;i++)verts*=i;
  edges.resize(verts);deg.assign(verts,0);depth.assign(verts,0);
  pairs.clear();listpairs(bit(w)-1,0);
  int perm[10];iota(perm,perm+w,0);int num=0,tot=0;
  do{
   ++tot;U less=0;
   for(int j=1;j<w;j++)for(int i=0;i<j;i++)less|=U(perm[i]<perm[j])<<(j*(j-1)/2+i);
   bool avoid=true;for(U test:pairs)if(!(test&less)||!(test&~less)){avoid=false;break;}
   if(!avoid)continue;
   int a=id(perm),b=id(perm+1);
   edges[a].push_back({b,less});deg[b]++;num++;
  }while(next_permutation(perm,perm+w));
  vector<int> q;
  for(int i=0;i<verts;i++)if(!deg[i])q.push_back(i);
  for(size_t i=0;i<q.size();i++)for(auto e:edges[q[i]])if(!--deg[e.v])q.push_back(e.v);
  require(int(q.size())==verts);
  reverse(q.begin(),q.end());
  vector<uint64_t> ways(verts,1);
  for(int i:q)for(auto e:edges[i])depth[i]=max(depth[i],1+depth[e.v]);
  for(int j=0;j<L;j++){
   vector<uint64_t> v(verts);
   for(int i=0;i<verts;i++)for(auto e:edges[i])v[i]+=ways[e.v];
   ways.swap(v);
  }
  cout<<"k="<<k<<" permutations="<<tot<<" graph edges="<<num<<" pair-only threshold="<<w+*max_element(depth.begin(),depth.end())<<" walks="<<accumulate(ways.begin(),ways.end(),0ULL)<<endl;
  for(int i:q)if(depth[i]>=L)walk(i);
  require(visited==accumulate(ways.begin(),ways.end(),0ULL));
  cout<<"direct triples="<<direct<<" transitive triples="<<indirect<<" transitive quadruples="<<quad<<" verified="<<visited<<endl;
 }
 // Disjoint equal-pattern sets covering the indicated position interval.
 bool cover(const vector<B>&family,B left){
  if(!left)return true;
  B pivot=left&(-left),used=0;
  for(B e:family)if((e&left)==e)used|=e;
  if(used!=left)return false;
  for(B e:family)if((e&pivot)&&(e&left)==e&&cover(family,left^e))return true;
  return false;
 }
 bool interval(const Order&a,int start,int t){
  int m=t*k,num=1;
  for(int i=2;i<=t;i++)num*=i;
  vector<vector<B>> groups(num);
  // Iterate all t-subsets using increasing adjacent bit-patterns.
  const B stop=bit(m);
  for(B word=bit(t)-1;word<stop;){
   B first=word&(-word),tmp=first+word;
   B set=word<<start;
   int r=0;
   for(B z=set;z;z&=z-1){
    int i=low(z);
    B rest=z&(z-1);
    if(rest){
     B higher=rest&a[i],other=rest^higher;
     for(B b=other;b;b&=b-1)if(!(a[low(b)]&bit(i))){r=-1;break;}
     if(r<0)break;
     r=r*countb(z)+countb(other);
    }
   }
   if(r>=0)groups[r].push_back(word);
   word=(((tmp^word)>>2)/first)|tmp;
  }
  for(auto&g:groups)if(int(g.size())>=k&&cover(g,stop-1))return true;
  return false;
 }
 bool sufficient(const Order&a,int t){
  for(int i=0;i<=n-k*t;i++)if(interval(a,i,t))return true;
  return false;
 }
 void walk(int v){
  if(int(path.size())<L){
   for(auto e:edges[v])if(depth[e.v]>=L-int(path.size())-1){path.push_back(e.mask);walk(e.v);path.pop_back();}
   return;
  }
  visited++;Order a{};
  for(int b=0;b<L;b++)for(int j=(b?w-1:1);j<w;j++)for(int i=0;i<j;i++){
    if((path[b]>>(j*(j-1)/2+i))&1)a[b+i]|=bit(b+j);else a[b+j]|=bit(b+i);
  }
  if(sufficient(a,3)){direct++;return;}
  for(int j=0;j<n;j++)for(int i=0;i<n;i++)if(a[i]&bit(j))a[i]|=a[j];
  for(int i=0;i<n;i++)require(!(a[i]&bit(i)));
  if(sufficient(a,3)){indirect++;return;}
  require(sufficient(a,4));quad++;
 }
 Job(int K,vector<int> witness):k(K),n(witness.size()+1),w(2*k),L(n-w+1){
  Order cmp{};B seen=0;
  for(int i=0;i<n-1;i++){
   seen|=bit(witness[i]-1);
   for(int j=0;j<n-1;j++)if(witness[i]<witness[j])cmp[i]|=bit(j);
  }
  require(seen==bit(n-1)-1);
  int tested=0;for(int t=2;t*k<n;t++)for(int i=0;i<n-t*k;i++){
    tested++;require(!interval(cmp,i,t));
  }
  cout<<"Avoider length="<<n-1<<" intervals="<<tested<<" all clear"<<endl;
  make();
 }
};
int main(){
 Job a(4,{1,17,2,4,16,15,14,8,9,10,11,12,7,6,5,13,18,3,19});
 Job b(5,{1,26,2,25,24,10,11,12,13,23,22,16,15,14,9,17,18,19,20,21,8,7,6,5,27,28,29,4,30,3});
}

