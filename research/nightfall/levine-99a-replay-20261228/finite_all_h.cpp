// Independently constructed overlapping finite-stack strategies.
// Bit 0 is the common coordinate; scores count ordered assignments.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Pair=array<vector<int>,2>;
Pair compose(const Pair& S,int h,const Pair& T,int m){
    Pair R;
    int N=1<<h, H=h+m-1;
    for(int k=0;k<2;k++){
        assert(S[k].front()==S[k].back()&&T[k].front()==T[k].back());
        for(int x=0;x<(1<<H);x++){
            int prefix=x&(N-1);
            if(prefix!=0&&prefix!=N-1)R[k].push_back(S[k][prefix]);
            else {
                int t=(x&1)|((x>>h)<<1), j=T[k][t];
                R[k].push_back(j==0?0:h+j-1);
            }
        }
        assert(R[k].front()==R[k].back());
    }
    return R;
}
uint64_t score(const Pair& S){
    uint64_t w=0;int N=S[0].size();
    assert(S[1].size()==size_t(N));
    for(int x=0;x<N;x++)for(int y=0;y<N;y++)
        w+=((x>>S[0][y])&1)*((y>>S[1][x])&1);
    return w;
}
int main(){
    Pair T2={vector<int>{0,0,1,0},vector<int>{0,0,1,0}};
    Pair T3={vector<int>{0,0,1,0,2,2,1,0},vector<int>{0,0,1,1,2,0,2,0}};
    assert(score(T2)==5&&score(T3)==22);
    Pair odd={vector<int>{0,0},vector<int>{0,0}};
    for(int h=1;h<=13;h++){
        Pair w=h%2?odd:compose(odd,h-1,T2,2);
        uint64_t den=1ULL<<(2*h),win=score(w);
        assert(win==7*den/20);
        cout<<h<<" "<<win<<" "<<den<<" PASS\n";
        if(h%2==0)odd=compose(odd,h-1,T3,3);
    }
}
