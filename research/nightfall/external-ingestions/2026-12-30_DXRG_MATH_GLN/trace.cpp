#include <charconv>
#include <fstream>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>
#include <array>
#include <stdexcept>
using namespace std;
int field(string_view s,string_view k){
 auto i=s.find(k);if(i==string_view::npos)return -1;
 i+=k.size();int n=-1;auto r=from_chars(s.data()+i,s.data()+s.size(),n);
 if(r.ec!=errc{})throw runtime_error("not int "+string(s.substr(i,60)));return n;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 const int N=22927371, M=752606;const array<int,3> target{676738,676830,679699};int root=752605;
 vector<array<int,3>> E(N),D(M);vector<array<char,3>> how(M);
 array<int,3> zero{};
 ifstream f(argv[1]); string s; long count=0;int ie_count=0; int seen_root=0;
 while(getline(f,s)){
  ++count; string_view x=s;
  auto id=field(x,"\"ie\":");
  if(id>=0){
   if(id!=ie_count++)throw runtime_error("expr ordering");array<int,3> v{};
   auto copy=[&](int a){if(a<0||a>=id)throw runtime_error("bad prior expr"); for(int j=0;j<3;j++)if(!v[j])v[j]=E[a][j];};
   if(x.starts_with("{\"app\":")){copy(field(x,"\"fn\":"));copy(field(x,"\"arg\":"));}
   else if(x.starts_with("{\"const\":")){int n=field(x,"\"name\":");if(n<=0||n>=M)throw runtime_error("const name");for(int j=0;j<3;j++)if(D[n][j])v[j]=n;}
   else if(x.find("\"forallE\":")!=string_view::npos||x.find("\"lam\":")!=string_view::npos){copy(field(x,"\"type\":"));copy(field(x,"\"body\":"));}
   else if(x.find("\"letE\":")!=string_view::npos){copy(field(x,"\"type\":"));copy(field(x,"\"value\":"));copy(field(x,"\"body\":"));}
   else if(x.find("\"proj\":")!=string_view::npos){copy(field(x,"\"struct\":"));}
   else if(x.find("\"mdata\":")!=string_view::npos) throw runtime_error("unhandled mdata");
   else if(x.find("\"bvar\":")==string_view::npos&&x.find("\"sort\":")==string_view::npos&&x.find("\"natVal\":")==string_view::npos&&x.find("\"strVal\":")==string_view::npos)throw runtime_error("unknown expression: "+s.substr(0,80));
   E[id]=v;continue;
  }
  if(x.starts_with("{\"thm\":")||x.starts_with("{\"def\":")||x.starts_with("{\"opaque\":")){
   int n=field(x,"\"name\":"), ty=field(x,"\"type\":"), val=field(x,"\"value\":");
   if(n<=0||n>=M||ty<0||val<0||ty>=ie_count||val>=ie_count)throw runtime_error("malformed decl");
   for(int j=0;j<3;j++){if(n==target[j]){D[n][j]=n;how[n][j]='S';}else if(E[val][j]){D[n][j]=E[val][j];how[n][j]='V';}else if(E[ty][j]){D[n][j]=E[ty][j];how[n][j]='T';}}
   if(n==root)seen_root++;
  }
 }
 if(ie_count!=N||seen_root!=1)throw runtime_error("incomplete stream");
 cout<<"Records "<<count<<" expressions "<<ie_count<<" root "<<root<<"\n";
 for(int j=0;j<3;j++){cout<<"target "<<target[j]<<": ";int n=root;int steps=0;while(n!=target[j]&&D[n][j]!=0&&steps++<2048){cout<<n<<" "<<how[n][j]<<" -> ";n=D[n][j];}cout<<n<<" "<<(n==target[j]?"REACHED":"NOT REACHED")<<"\n";}
}
