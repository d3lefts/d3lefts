#include<bits/stdc++.h>
using namespace std;
const int P=1000003;
int mul(int x,int y){return (long long)x*y%P;}
int inv(int x){int r=1;for(int a=P-2;a;a>>=1,x=mul(x,x))if(a&1)r=mul(x,r);return r;}
using row=vector<pair<int,int>>;
int main(int argc,char**argv){
 ios::sync_with_stdio(0);cin.tie(0);
 int n,t,m;cin>>n>>t;vector<row>B(n),all;int cnt=0;long long nz=0;
 while(cin>>m){row v(m);for(auto&[x,y]:v){cin>>x>>y;y=(y%P+P)%P;}sort(v.begin(),v.end());all.push_back(move(v));}
 if(argc>1)stable_sort(all.begin(),all.end(),[](const row&a,const row&b){return a.size()<b.size();});
 row temp;int r=0;
 for(auto&v:all){
 cnt++;if(cnt%5000==0)cerr<<cnt<<" "<<r<<" "<<nz<<endl;
 while(v.size()){
 auto [k,c]=v[0];
 if(k>=n){cerr<<"FAIL at "<<cnt<<" of "<<all.size()<<" rank "<<r<<" residual";for(auto e:v)cerr<<" "<<e.first-n<<":"<<e.second;cerr<<endl;return 1;}
 auto &u=B[k];
 if(!u.size()){int a=inv(c);for(auto&[i,x]:v)x=mul(x,a);r++;nz+=v.size();u=move(v);break;}
 if(v.size()<u.size()){int a=inv(c);for(auto&[i,x]:v)x=mul(x,a);v.swap(u);c=1;} temp.clear();int l=0;
 for(auto [i,x]:u){
 while(l<v.size()&&v[l].first<i)temp.push_back(v[l++]);
 int y= P-mul(x,c); if(l<v.size()&&v[l].first==i)y+=v[l++].second;
 if(y>=P)y-=P;if(y)temp.emplace_back(i,y);
 }
 while(l<v.size())temp.push_back(v[l++]);v.swap(temp);
 }
 }
 cerr<<"PASS "<<r<<"/"<<n<<" stored "<<nz<<endl;
 vector<vector<int>>ans(n+t,vector<int>(t));for(int a=0;a<t;a++)ans[n+a][a]=1;
 for(int k=n-1;k>=0;k--)if(B[k].size()){
 for(auto[j,c]:B[k])if(k!=j)for(int a=0;a<t;a++)ans[k][a]=(ans[k][a]+P-mul(c,ans[j][a]))%P;
 for(int a=0;a<t;a++)if(ans[k][a])cout<<k<<" "<<a<<" "<<ans[k][a]<<"\n";
 }
}
