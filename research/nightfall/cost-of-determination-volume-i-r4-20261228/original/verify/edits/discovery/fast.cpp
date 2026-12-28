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
 vector<long long> a(n+t+10);int wcnt=1+(n+t)/64;
 vector<uint64_t> bits(wcnt);
 auto mark=[&](int i){bits[i>>6]|=1ULL<<(i&63);};
 int top;
 auto find=[&](){while(top<wcnt && !bits[top])top++;if(top==wcnt)return n+t;int j=__builtin_ctzll(bits[top]);bits[top]&=bits[top]-1;return 64*top+j;};
 int r=0;
 for(auto&v:all){
 cnt++;
 if(cnt%10000==0)cerr<<cnt<<" "<<r<<" "<<nz<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
 top=v.front().first>>6;
 for(auto [i,x]:v)mark(i),a[i]=x;
 for(int k=find();k<n+t;k=find()){
 int c=a[k]%P;a[k]=0;
 if(c==0)continue;
 if(k>=n){cerr<<"FAIL at "<<cnt<<" of "<<all.size()<<" rank "<<r<<" residual "<<k-n<<":"<<c<<endl;return 1;}
 auto &u=B[k];
 if(!u.size()){
 int d=inv(c);
 u.emplace_back(k,1);
 for(int i=find();i<n+t;i=find()){int x=a[i]%P;a[i]=0;if(x)u.emplace_back(i,mul(x,d));}
 r++;nz+=u.size();break;
 }
 c=P-c;for(size_t j=1;j<u.size();j++){auto [i,x]=u[j];mark(i);a[i]+=(long long)c*x;}
 }
 }
 cerr<<"PASS "<<r<<"/"<<n<<" stored "<<nz<<endl;
 vector<vector<int>>ans(n+t,vector<int>(t));for(int i=0;i<t;i++)ans[n+i][i]=1;
 for(int k=n-1;k>=0;k--)if(B[k].size()){
 for(auto[j,c]:B[k])if(k!=j)for(int i=0;i<t;i++)ans[k][i]=(ans[k][i]+P-mul(c,ans[j][i]))%P;
 for(int i=0;i<t;i++)if(ans[k][i])cout<<k<<" "<<i<<" "<<ans[k][i]<<"\n";
 }
}
