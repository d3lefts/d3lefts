// Direct overlap for g(t+x), x=2k/N. Input is the validated height list.
#include <iostream>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <string>
using namespace std;
using U=__uint128_t;
string decimal(U v) {
    string out;
    do {out+=char('0'+v%10); v/=10;} while(v);
    reverse(out.begin(),out.end());
    return out;
}
int main(){
    constexpr int N=54784;
    constexpr uint64_t D=1ULL<<50;
    vector<uint64_t> h(N);
    U mass=0;
    for(auto &a:h){if(!(cin>>a)||a>D) return 1; mass+=a;}
    string extra;
    if(cin>>extra || 2*mass!=U(N)*D) return 2;
    // Each sum is bounded by N D^2 < 2^116.
    for(int k=-N;k<=N;k++){
        U v=0;
        for(int i=max(0,-k);i<min(N,N-k);i++) v+=U(h[i])*(D-h[i+k]);
        cout<<k<<" "<<decimal(v)<<"\n";
    }
}
