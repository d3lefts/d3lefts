// Untrusted certificate search: derived from v2.1 replay.cpp.
// Only its concrete clauses are inputs to the Lean proof producer.
#include <bits/stdc++.h>
using namespace std; using U=uint32_t;
int rankp(const vector<int>&p){int r=0;for(int i=0;i<(int)p.size();++i){int c=0;for(int j=i+1;j<(int)p.size();++j)c+=p[j]<p[i];r=r*(p.size()-i)+c;}return r;}
bool pairmatch(const vector<int>&p,U m,bool inc){if(!m)return true;int i=__builtin_ctz(m);m^=1u<<i;for(U q=m;q;q&=q-1){int j=__builtin_ctz(q);if((p[i]<p[j])==inc && pairmatch(p,m^(1u<<j),inc))return true;}return false;}
struct Edge{int to;vector<int> p;};
set<vector<int>> clauses;
int var(int i,int j,int N){assert(i<j);return i*N+j+1;}
void record(const vector<U>&r,int N,int s,const vector<U>&sol){
 vector<int> c;for(U m:sol){vector<int>v;for(U q=m;q;q&=q-1)v.push_back(s+__builtin_ctz(q));
 for(int a:v)for(int b:v)if(a<b){assert(((r[a]>>b)&1)^((r[b]>>a)&1));c.push_back((r[a]&(1u<<b))?-var(a,b,N):var(a,b,N));}}
 sort(c.begin(),c.end());clauses.insert(c);
}
bool cover(const vector<vector<U>>&by,U m,unordered_set<U>&bad,vector<U>&sol){if(!m)return true;if(bad.count(m))return false;int best=-1,n=INT_MAX;for(U q=m;q;q&=q-1){int i=__builtin_ctz(q),c=0;for(U a:by[i])if((a&m)==a)++c;if(c<n){n=c;best=i;}if(!n)break;}if(n)for(U a:by[best])if((a&m)==a){sol.push_back(a);if(cover(by,m^a,bad,sol))return true;sol.pop_back();}bad.insert(m);return false;}
bool findcover(const vector<U>&r,int k,int t,int s,vector<U>&sol,int&pat){int n=k*t,f=1;for(int i=2;i<=t;i++)f*=i;vector<vector<U>>g(f);vector<int>x;function<void(int,U)>gen=[&](int i,U m){if((int)x.size()==t){vector<int>a(t);for(int j=0;j<t;j++)for(int l=j+1;l<t;l++){if(r[s+x[j]]&(1u<<(s+x[l])))a[l]++;else if(r[s+x[l]]&(1u<<(s+x[j])))a[j]++;else return;}g[rankp(a)].push_back(m);return;}for(int j=i;j<=n-t+(int)x.size();j++){x.push_back(j);gen(j+1,m|(1u<<j));x.pop_back();}};gen(0,0);U all=(1u<<n)-1;for(int a=0;a<f;a++){if((int)g[a].size()<k)continue;vector<vector<U>>by(n);U uni=0;for(U m:g[a]){uni|=m;for(U q=m;q;q&=q-1)by[__builtin_ctz(q)].push_back(m);}if(uni!=all)continue;unordered_set<U>bad;sol.clear();if(cover(by,all,bad,sol)){pat=a;return true;}}return false;}
void run(int k,int N){int w=2*k,L=N-w+1,v=1;for(int i=2;i<w;i++)v*=i;vector<vector<Edge>>g(v);vector<int>p(w);iota(p.begin(),p.end(),0);int edges=0;do{if(pairmatch(p,(1u<<w)-1,true)||pairmatch(p,(1u<<w)-1,false))continue;int a=rankp(vector<int>(p.begin(),p.end()-1)),b=rankp(vector<int>(p.begin()+1,p.end()));g[a].push_back({b,p});++edges;}while(next_permutation(p.begin(),p.end()));
vector<int>memo(v,-1),active(v);function<int(int)>depth=[&](int a){if(memo[a]>=0)return memo[a];assert(!active[a]);active[a]=1;int d=0;for(auto&e:g[a])d=max(d,1+depth(e.to));active[a]=0;return memo[a]=d;};for(int a=0;a<v;a++)depth(a);
uint64_t count=0,tr=0,qu=0;vector<const Edge*>path;function<void(int,int)>dfs=[&](int a,int l){if(l==L){++count;vector<U>r(N);for(int o=0;o<L;o++)for(int i=0;i<w;i++)for(int j=0;j<w;j++)if(path[o]->p[i]<path[o]->p[j])r[o+i]|=1u<<(o+j);vector<U>s;int pat;for(int o=0;o+3*k<=N;o++)if(findcover(r,k,3,o,s,pat)){++tr;record(r,N,o,s);return;}for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(r[j]&(1u<<i))r[j]|=r[i];for(int o=0;o+4*k<=N;o++)if(findcover(r,k,4,o,s,pat)){++qu;record(r,N,o,s);return;}cerr<<"UNCLOSED "<<count<<endl;exit(2);}if(memo[a]<L-l)return;for(auto&e:g[a])if(memo[e.to]>=L-l-1){path.push_back(&e);dfs(e.to,l+1);path.pop_back();}};for(int a=0;a<v;a++)if(memo[a]>=L)dfs(a,0);
cerr<<"k="<<k<<" vertices="<<v<<" edges="<<edges<<" walks="<<count<<" triples="<<tr<<" quads="<<qu<<" distinct="<<clauses.size()<<endl;
for(auto&c:clauses){for(int z:c)cout<<z<<" ";cout<<"0\n";}}
int main(int argc,char**argv){if(argc!=2)return 1;int k=atoi(argv[1]);if(k==4)run(4,20);else if(k==5)run(5,31);else return 1;}
