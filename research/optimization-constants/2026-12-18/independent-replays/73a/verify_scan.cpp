#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using V=std::array<long long,3>;
using T=std::array<V,4>;
auto sub(V a,V b)->V{return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};}
auto dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
auto cross(V a,V b)->V{return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
auto rem(long long a,long long d){auto r=a%d;return r<0?r+d:r;}
bool has_cavity(V k,T t) {
    auto p=t[0], q=sub(t[1],p), r=sub(t[2],p), v=sub(k,p);
    auto d=std::abs(dot(v,cross(q,r)));
    auto b=-dot(v,cross(r,t[3])), c=-dot(v,cross(t[3],q));
    for(long long j=1;j<d;++j) {
        auto A=rem(j*b,d),B=rem(j*c,d);
        if(A+B+j>d)continue;
        bool ok=true;
        for(int i=0;i<3;++i) if((j*v[i]+A*q[i]+B*r[i])%d)ok=false;
        if(ok)return true;
    }
    return false;
}
bool short_chord(V k,T t,const std::vector<V>& dirs) {
    auto p=t[0], q=sub(t[1],p), r=sub(t[2],p), v=sub(k,p), n=cross(q,r), m=cross(r,v), o=cross(v,q);
    auto d=dot(v,n); if(!d)return false;
    const auto s=d<0?-1:1;d*=s;
    for(auto w:dirs) {
        if(w==V{0,0,0})continue;
        auto J=s*dot(w,n),A=s*dot(w,m),B=s*dot(w,o),E=-J-A-B;
        if(500*(std::max(0LL,J)+std::max(0LL,A)+std::max(0LL,B)+std::max(0LL,E))>=183*d)continue;
        bool ok=true;
        for(int i=0;i<3;++i)if(J*v[i]+A*q[i]+B*r[i]!=d*w[i])ok=false;
        if(ok)return true;
    }
    return false;
}
int main() {
    int m,n,d,a,b;if(!(std::cin>>m>>n>>d>>a>>b))return 2;
    std::vector<V> ps(m),dirs(d);std::vector<T> ts(n);
    auto load=[](V& v){for(auto& x:v)std::cin>>x;};
    for(auto& p:ps)load(p);
    for(auto& t:ts)for(auto& p:t)load(p);
    for(auto& v:dirs)load(v);
    if(!std::cin)return 3;
    for(int i=-49;i<=49;++i)for(int j=-49;j<=49;++j)for(int k=-49;k<=49;++k) {
        V v{i+a*k,j+b*k,k};
        if(std::any_of(ps.begin(),ps.end(),[&](auto p){auto q=sub(v,p);return !(q[0]%2||q[1]%2||q[2]%2);}))continue;
        if(std::any_of(ts.begin(),ts.end(),[&](auto t){return has_cavity(v,t);}))continue;
        if(std::any_of(ts.begin(),ts.end(),[&](auto t){return short_chord(v,t,dirs);}))continue;
        std::cout<<v[0]<<' '<<v[1]<<' '<<v[2]<<'\n';
    }
}
