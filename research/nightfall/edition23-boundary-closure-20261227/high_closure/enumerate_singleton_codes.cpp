#include <array>
#include <vector>
#include <cstdio>
#include <algorithm>
#include <set>
#include <numeric>
using namespace std;
array<int,5> a[243];long long ns[7]={};int S[7];set<array<int,5>> iso[7];
int dist(int i,int j){int n=0;for(int k=0;k<5;k++)n+=a[i][k]!=a[j][k];return n;}
void canon(int n){int p[6];iota(p,p+n,0);array<int,5> best={999,999,999,999,999};
 do{array<int,5> C{};for(int k=0;k<5;k++){int rel[3]={-1,-1,-1},r=0;for(int j=0;j<n;j++){int v=a[S[p[j]]][k];if(rel[v]<0)rel[v]=r++;C[k]=3*C[k]+rel[v];}}sort(C.begin(),C.end());if(C<best)best=C;}while(next_permutation(p,p+n));iso[n].insert(best);}
void rec(int n,int lo){ns[n]++;canon(n);if(n==6)return;for(int i=lo;i<243;i++){bool ok=1;for(int j=0;j<n;j++)if(dist(i,S[j])<4){ok=0;break;}if(ok){S[n]=i;rec(n+1,i+1);}}}
int main(){for(int i=0;i<243;i++){int j=i;for(int k=0;k<5;k++)a[i][k]=j%3,j/=3;}S[0]=0;rec(1,1);for(int n=1;n<=6;n++){fprintf(stderr,"%d %lld %zu\n",n,ns[n],iso[n].size());for(auto C:iso[n]){printf("%d",n);int den=1;for(int j=1;j<n;j++)den*=3;for(int j=0;j<n;j++){printf(" ");for(int k=0;k<5;k++)printf("%d",C[k]/den%3);den/=3;}printf("\n");}}}
