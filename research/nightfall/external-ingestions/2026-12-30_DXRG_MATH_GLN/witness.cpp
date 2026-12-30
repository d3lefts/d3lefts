#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
using namespace std;
int num(string_view s,string_view k){
 auto i=s.find(k);if(i==string_view::npos)return -1;
 i+=k.size();int n=-1;auto q=from_chars(s.data()+i,s.data()+s.size(),n);
 if(q.ec!=errc{})throw runtime_error("bad number");return n;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 constexpr int N=22927371,M=752606;
 const vector<vector<int>> paths={{752605,752597,697567,695428,685341,680059,679343,677796,677239,677199,677166,677107,676957,676830,676738},
 {752605,752597,697567,695428,685341,680059,679908,679847,679750,679699}};
 set<pair<int,int>> targets;for(auto &p:paths)for(size_t i=1;i<p.size();i++)targets.emplace(p[i-1],p[i]);
 vector<array<int,3>> E(N,{-1,-1,-1});vector<int> vals(M,-1);
 ifstream f(argv[1]);string s;int next=0;
 while(getline(f,s)){
  string_view x=s;int i=num(x,"\"ie\":");
  if(i>=0){
   if(i!=next++)throw runtime_error("nonsequential expression ID");
   auto a=E[i]; 
   if(x.starts_with("{\"app\":"))a={num(x,"\"fn\":"),num(x,"\"arg\":"),-1};
   else if(x.starts_with("{\"const\":"))a={-2-num(x,"\"name\":"),-1,-1};
   else if(x.find("\"forallE\":")!=string_view::npos||x.find("\"lam\":")!=string_view::npos)a={num(x,"\"body\":"),num(x,"\"type\":"),-1};
   else if(x.find("\"letE\":")!=string_view::npos)a={num(x,"\"body\":"),num(x,"\"value\":"),num(x,"\"type\":")};
   else if(x.find("\"proj\":")!=string_view::npos)a={num(x,"\"struct\":"),-1,-1};
   else if(x.find("\"mdata\":")!=string_view::npos)throw runtime_error("unexpected mdata");
   for(int z:a)if(z>=i)throw runtime_error("bad expression edge");E[i]=a;
  }else if(x.starts_with("{\"thm\":")||x.starts_with("{\"def\":")||x.starts_with("{\"opaque\":")){
   int n=num(x,"\"name\":"),v=num(x,"\"value\":");if(n<=0||n>=M||v<0||v>=next)throw runtime_error("malformed declaration value");vals[n]=v;
  }
 }
 if(next!=N)throw runtime_error("truncated stream");
 vector<int> parent(N,-1);vector<uint8_t> marked(N,0);uint8_t epoch=0;
 cout<<"[\n"; bool first=true;
 for(auto [source,target]:targets){
  ++epoch;int start=vals[source];if(start<0)throw runtime_error("missing declaration");vector<int> st{start};
  marked[start]=epoch;int end=-1;parent[start]=-1;
  while(!st.empty()){
   int i=st.back();st.pop_back();auto a=E[i];
   if(a[0]==-2-target){end=i;break;}
   for(int z:a)if(z>=0&&marked[z]!=epoch){parent[z]=i;marked[z]=epoch;st.push_back(z);}
  }
  if(end<0)throw runtime_error("direct edge not found");
  vector<int> trace;for(int i=end;i>=0;i=parent[i])trace.push_back(i);reverse(trace.begin(),trace.end());
  if(!first)cout<<",\n";first=false;cout<<" {\"source\":"<<source<<",\"target\":"<<target<<",\"expressions\":[";
  for(size_t j=0;j<trace.size();j++){if(j)cout<<",";cout<<trace[j];}cout<<"]}";
 }
 cout<<"\n]\n";
}
