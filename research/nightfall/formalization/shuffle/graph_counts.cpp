// Untrusted generation. All cut rows and polynomial recurrences are checked in Lean.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <limits>
#include <vector>
using namespace std;
using U=uint64_t;
using Cuts=array<int,2>;
int fact(int n){int f=1;for(int i=2;i<=n;i++)f*=i;return f;}
vector<int> decode(int n,int r){
  if(!n)return {};
  int z=r%n; auto p=decode(n-1,r/n);
  for(int &a:p)a+=(a>=z);
  p.insert(p.begin(),z);
  return p;
}
int rankrev(const vector<int>& p){
  int r=0;
  for(int i=int(p.size())-1;i>=0;i--){
    int c=0;for(int j=i+1;j<int(p.size());j++)c+=p[j]<p[i];
    r=r*(int(p.size())-i)+c;
  }
  return r;
}
vector<int> erase(const vector<int>&p,int j){auto q=p;q.erase(q.begin()+j);return q;}
template<class T> void printlist(const vector<T>&v){
  cout<<"[";bool first=true;for(auto x:v){if(!first)cout<<",";first=false;cout<<x;}cout<<"]";
}
void add(U &x,U y){assert(y<=numeric_limits<U>::max()-x);x+=y;}
int main(){
  vector<vector<Cuts>> tabs(6);
  cout<<"{\"cuts\":{";
  for(int k=1;k<=5;k++){
    int w=2*k,V=fact(w-1);
    tabs[k].resize(V);
    for(int r=0;r<V;r++){
      auto p=decode(w-1,r);assert(rankrev(p)==r);
      int lo=0,hi=w;
      for(int j=0;j<w-1;j++){
        bool inc=true,dec=true;
        if(k>1){
          int code=rankrev(erase(p,j)),width=w-2;
          auto c=tabs[k-1][code/width];int z=code%width;
          inc=c[1]<=z;dec=z<c[0];
        }
        if(dec)lo=max(lo,p[j]+1);
        if(inc)hi=min(hi,p[j]+1);
      }
      tabs[k][r]={lo,hi};
    }
    if(k<=4){
      if(k>1)cout<<",";
      cout<<"\""<<k<<"\":[";
      for(int r=0;r<V;r++){if(r)cout<<",";cout<<"["<<tabs[k][r][0]<<","<<tabs[k][r][1]<<"]";}
      cout<<"]";
    }
  }
  cout<<"},\"graphs\":{";
  for(int k:{4,5}){
    int w=2*k,V=fact(w-1),L=k==4?13:22;
    vector<vector<int>> next(V);
    vector<int> indegree(V);
    U edge=0,walk=0;int depth=0;
    for(int r=0;r<V;r++){
      auto c=tabs[k][r];
      auto p=decode(w-1,r);
      for(int z=c[0];z<c[1];z++){
        auto window=decode(w,r*w+z);
        // Independent direct suffix standardization (not the optimized deletion formula).
        int q=rankrev(erase(window,w-1));
        assert(q>=0&&q<V);
        int q2=rankrev(erase(p,w-2))*(w-1)+z-(p.back()<z);
        assert(q==q2);
        next[r].push_back(q);indegree[q]++;edge++;
      }
    }
    vector<vector<U>> poly(V);
    vector<int> state(V);
    function<void(int)> dfs=[&](int r){
      if(state[r]==2)return;
      assert(state[r]==0);state[r]=1;
      poly[r]={1};
      for(int q:next[r]){
        dfs(q);
        if(poly[r].size()<poly[q].size()+1)poly[r].resize(poly[q].size()+1);
        for(size_t j=0;j<poly[q].size();j++)add(poly[r][j+1],poly[q][j]);
      }
      assert(poly[r].back()>0);state[r]=2;
    };
    for(int r=0;r<V;r++){dfs(r);if(L<int(poly[r].size()))add(walk,poly[r][L]);depth=max(depth,int(poly[r].size())-1);}
    assert(edge==(k==4?2632:132764));
    assert(walk==(k==4?302:107480));
    assert(depth==(k==4?18:34));
    cerr<<"k="<<k<<" V="<<V<<" E="<<edge<<" walks="<<walk<<" depth="<<depth<<"\n";
    if(k==5)cout<<",";
    cout<<"\""<<k<<"\":{\"rows\":[";
    for(int r=0;r<V;r++){
      if(r)cout<<",";
      cout<<"["<<next[r].size()<<","<<(L<int(poly[r].size())?poly[r][L]:0)<<","<<poly[r].size()-1<<"]";
    }
    cout<<"],\"poly\":[";
    for(int r=0;r<V;r++){if(r)cout<<",";printlist(poly[r]);}
    cout<<"]}";
  }
  cout<<"}}\n";
}
