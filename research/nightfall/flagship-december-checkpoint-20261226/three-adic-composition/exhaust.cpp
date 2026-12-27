// Independent depth-first traversal. Gaussian integers only, scale 10 per use.
// Basis index 4*a + 2*b + c. Matrix rows are indexed by output. No pruning.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using I=std::int64_t;
struct Z { I x=0,y=0; };
struct Mat { Z a[8][8]{}; };
using namespace std;
I count_at[10]{}, zeros1[10]{}, zeros2[10]{}, kills[10]{};
Mat apply_off(const Mat& m,int i,int j) {
    Mat n;
    for(int b=0;b<8;b++) {
        if((b&i)&&(b&j)) continue;
        for(int c=0;c<8;c++){
            auto u=m.a[b][c];
            if (b&i) n.a[b][c]={-6*u.x-8*u.y,8*u.x-6*u.y};
            else {
                auto v=m.a[b^j][c];
                n.a[b][c]={5*(u.x-u.y+v.x+v.y),5*(u.x+u.y+v.y-v.x)};
            }
        }
    }
    return n;
}
unsigned support(const Mat& m){
    unsigned bitmask=0;
    for(unsigned b=0;b<8;b++)
        for(int c=0;c<8;c++)
            if(m.a[b][c].x||m.a[b][c].y){bitmask|=1u<<b;break;}
    return bitmask;
}
void visit(const Mat& m,int depth) {
    ++count_at[depth];
    unsigned rows=support(m);
    int clean=(!(rows&0xF0u))+(!(rows&0xCCu))+(!(rows&0xAAu));
    zeros1[depth]+=(clean>=1);
    zeros2[depth]+=(clean>=2);
    kills[depth]+=(rows==0);
    if(depth<9)
        for(int a:{4,2,1}) for(int b:{4,2,1}) if(a!=b)
            visit(apply_off(m,a,b),depth+1);
}
int main() {
    Mat m;
    for (int i=0;i<8;i++)m.a[i][i].x=1;
    visit(m,0);
    cout<<"depth words one_zero two_zeros forced_click\n";
    I n=1;
    for(int d=0;d<=9;d++,n*=6) {
        cout<<d<<" "<<count_at[d]<<" "<<zeros1[d]<<" "<<zeros2[d]<<" "<<kills[d]<<"\n";
        assert(count_at[d]==n);
        assert( (zeros1[d]>0)==(d>=5) && (zeros2[d]>0)==(d>=7) && !kills[d] );
    }
    for(int step:{12,31,23,23,31,21,32,32,21,13})
        m=apply_off(m,1<<(3-step/10),1<<(3-step%10));
    assert(!support(m));
    cout<<"PASS exhaustive exact lower bounds through depth nine and ten-call word\n";
}
