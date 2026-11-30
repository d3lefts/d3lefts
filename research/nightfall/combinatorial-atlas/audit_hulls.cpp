#include <iostream>
#include <vector>
#include <set>
#include <array>
using namespace std;
int main(){for(int n:{6,7}){vector<unsigned> tri,quad;auto edge=[](int a,int b){return 1u<<(b*(b-1)/2+a);};for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){unsigned x=edge(a,b)|edge(a,c)|edge(b,c);tri.push_back(x);for(int d=c+1;d<n;d++)quad.push_back(x|edge(a,d)|edge(b,d)|edge(c,d));}unsigned end=1u<<(n*(n-1)/2);set<array<int,3>> pts;int good=0;for(unsigned g=0;g<end;g++){bool ok=true;for(auto q:quad)if((g&q)==q||!(g&q)){ok=false;break;}if(!ok)continue;int t=0,b=0;for(auto q:tri){t+=(g&q)==q;b+=!(g&q);}pts.insert({__builtin_popcount(g),t,b});good++;}cerr<<n<<" admissible labeled "<<good<<" distinct triples "<<pts.size()<<"\n";for(auto p:pts)cout<<n<<","<<p[0]<<","<<p[1]<<","<<p[2]<<"\n";}}
