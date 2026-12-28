// Independent search over all 2^m cell counts. No surplus or convexity bound.
#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
using namespace std;
using vec = array<int,8>;
long long C[33][33];
int n=32,p,a,m,k;
vec counts{},bestfirst{},bestwidth{};
long long tested,feasible,passed,best,bestcount;
bool can_omit(int j,int need,vec budget){
    if(!need) return true;
    if(j>=k) return false;
    int u=min(need,counts[j]);
    for(int t=0;t<m;t++) if(j&(1<<t)) u=min(u,budget[t]);
    for(int x=u;x>=0;x--){
        vec next=budget;
        for(int t=0;t<m;t++) if(j&(1<<t)) next[t]-=x;
        if(can_omit(j+1,need-x,next)) return true;
    }
    return false;
}
void evaluate(){
    ++tested;
    vec width{},budget{};
    for(int t=0;t<m;t++){
        for(int j=1;j<k;j++) if(j&(1<<t)) width[t]+=counts[j];
        budget[t]=width[t]-p;
        if(budget[t]<0) return;
    }
    ++feasible;
    if(can_omit(0,n-p-a+1,budget)) return;
    ++passed;
    // Number of a-sets meeting every initial row by inclusion-exclusion.
    long long value=m;
    for(int I=0;I<k;I++){
        int outside=0;
        for(int j=0;j<k;j++) if(!(j&I)) outside+=counts[j];
        value+=(__builtin_popcount(I)%2 ? -1:1)*C[outside][a];
    }
    if(value>best){best=value;bestfirst=counts;bestwidth=width;bestcount=1;}
    else if(value==best) ++bestcount;
}
void gen(int j,int left){
    if(j==k-1){counts[j]=left;evaluate();return;}
    for(int i=0;i<=left;i++){counts[j]=i;gen(j+1,left-i);}
}
int main(){
    for(int i=0;i<=32;i++){
        C[i][0]=1;
        for(int j=1;j<=i;j++) C[i][j]=C[i-1][j-1]+C[i-1][j];
    }
    for(p=13;p<=14;p++){
        a=p==13?16:14;
        m=p==13?3:2;
        k=1<<m;
        tested=feasible=passed=best=bestcount=0;
        gen(0,32);
        cout<<"p="<<p<<" a="<<a<<" m="<<m<<" patterns="<<tested<<" feasible="<<feasible
            <<" Cp>=p+a "<<passed<<" maximizing patterns="<<bestcount<<"\n";
        cout<<"first achieving counts (mask 0 upwards)";
        for(int j=0;j<k;j++)cout<<" "<<bestfirst[j];
        cout<<"\nwidths";
        for(int t=0;t<m;t++)cout<<" "<<bestwidth[t];
        cout<<"\nbest upper numerator "<<best<<" ratio "<<best<<"/"<<m<<"\n";
        assert(best==(p==13?601079934:471435362));
        // Other m or a pairs are strictly subcritical by the capacity bound.
        // For all m>32 the cap C(32,16)/33 decreases further.
        for(int h=1;h<=33;h++)
           for(int b=0;b<=n-p && b+p<=h*p;b++){
              if(h==m && a==b)continue;
              assert(C[n][b]*m<best*h);
           }
    }
}
