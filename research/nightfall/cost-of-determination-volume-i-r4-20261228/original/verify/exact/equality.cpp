// Theorem 3.9. Construct all candidate covers independently of overlaps.cpp.
// Count labelled extra rows using occupancy vectors and binomial multiplicities.
// Only the counts of an extra row within the membership cells matter.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
using I = std::int64_t;
using V = std::array<int,8>;
I choose[33][33];

struct Family {
    V c{}; // c[mask] labels belong to exactly these members of F
    int m, a, p, all;
    I vectors=0, labelled=0, mandatory=0, excluded=0;
    Family(int M,int A,int P):m(M),a(A),p(P),all((1<<M)-1){}
    // For every mask J store how many available labels are outside the union J.
    // The number of a-sets with support mask contained in B is choose[free[~B]][a].
    void extensions(int cell, V free, I ways){
        if(cell>all){
            ++vectors;
            labelled += ways;
            I avoiding[8]={};
            for(int b=0;b<=all;b++) avoiding[b]=choose[free[all^b]][a];
            // Subset inversion gives exact counts by union of visited cells.
            for(int t=1;t<=all;t*=2)
                for(int b=0;b<=all;b++) if(b&t) avoiding[b]-=avoiding[b^t];
            I rejected=avoiding[all]; // passes F, misses this extra row E
            int width=32-free[0];
            bool contains=false;
            for(int t=1;t<=all;t*=2) contains |= (free[t]==free[0]);
            bool allowed=width>=32-a || contains;
            assert(rejected>=0);
            assert(allowed==(rejected<=1));
            if(rejected==1){
                assert(width==32-a && !contains);
                mandatory+=ways;
            }
            if(!allowed && width>=p) excluded+=ways;
            if(allowed && rejected==0){
                // No extra admissible row can replace two of the selected
                // witnesses that each miss precisely one member of F.
                int kinds=0;
                for(int t=1;t<=all;t*=2) kinds+=avoiding[all^t]>0;
                assert(kinds<=1);
            }
            return;
        }
        for(int k=0;k<=c[cell];k++){
            V next=free;
            for(int j=0;j<=all;j++) if(!(j&cell)) next[j]+=k;
            extensions(cell+1,next,ways*choose[c[cell]][k]);
        }
    }
    void check(){
        int total=0;
        for(int u=1;u<=all;u++) total+=c[u];
        assert(total==32);
        for(int t=1;t<=all;t*=2){
            int hits=0;
            for(int u=1;u<=all;u++) if(t&u) hits+=c[u];
            assert(hits==(m==3?14:16));
        }
        // Separate dynamic programs over individual labels. The first
        // counts a-sets by hit mask. The second minimizes the purchase
        // while saturating each count at p.
        I d[17][8]={}; d[0][0]=1;
        int cost[15][15][15];
        for(auto& X:cost) for(auto& Y:X) for(int& z:Y) z=99;
        cost[0][0][0]=0;
        for(int u=1;u<=all;u++) for(int n=0;n<c[u];n++){
            for(int k=a;k>0;k--) for(int b=0;b<=all;b++) d[k][u|b]+=d[k-1][b];
            for(int i=p;i>=0;i--) for(int j=p;j>=0;j--)
              for(int k=(m==3?p:0);k>=0;k--){
                if(cost[i][j][k]==99) continue;
                int& to=cost[i+((u&1)&&i<p)][j+((u&2)&&j<p)][k+((u&4)&&k<p)];
                to=std::min(to,cost[i][j][k]+1);
              }
        }
        assert(cost[p][p][m==3?p:0]==a+p && (m-1)*p<a+p);
        assert(d[a][all]+m==(m==3?601079934:471435362));
        for(int b=0;b<=all;b++){
            if(b==all)continue;
            int missing=__builtin_popcount(all^b);
            assert(d[a][b]==(missing==1?(m==3?153:120):0));
        }
        extensions(1,V{},1);
        assert(labelled==(I(1)<<32) && mandatory==d[a][all]);
    }
};

int main(){
    for(int n=0;n<=32;n++){
        choose[n][0]=1;
        for(int k=1;k<=n;k++) choose[n][k]=choose[n-1][k]+choose[n-1][k-1];
    }
    for(int m:{3,2}){
        I classes=0,vectors=0,rows=0,excluded=0;
        auto test=[&](Family f){
            f.check();
            classes++; vectors+=f.vectors; rows+=f.labelled; excluded+=f.excluded;
        };
        if(m==2){
            Family f(2,14,14); f.c[1]=f.c[2]=16; test(f);
        }else{
            // Choose the triple and pair populations independently.
            // Singletons are fixed by the row widths. Reject inconsistent totals.
            for(int t=0;t<=14;t++) for(int x=0;x<=14-t;x++)
              for(int y=0;y<=14-t-x;y++) for(int z=0;z<=14-t;z++){
                int i=14-x-y-t,j=14-x-z-t,k=14-y-z-t;
                if(j<0||k<0||i+j+k+x+y+z+t!=32) continue;
                Family f(3,16,13); f.c={0,i,j,x,k,y,z,t}; test(f);
              }
        }
        assert(classes==(m==3?161:1));
        std::cout<<"p="<<(m==3?13:14)<<" ordered cover types="<<classes
                 <<" extra-row count vectors="<<vectors<<" labelled choices="<<rows
                 <<" excluded feasible choices="<<excluded<<"\n";
    }
}
