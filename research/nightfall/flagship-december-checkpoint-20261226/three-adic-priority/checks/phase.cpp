// Coefficients of 2^d M(z), M the product of d quiet Kraus maps.
// No floating point, tolerances, pruning or choice of a phase.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
struct G { int32_t a,b; };
struct Mat { G e[8][8][11]{}; };
long long seen[11]{},miss[11]{},minor[11]{},monos[11]{};
long long detailed[11]{};
const int names[]={12,13,21,23,31,32};
// Tensor-basis order 000 ... 111, wire 1 most significant.
// b starts at zero. Each call folds the factor 2 into the coefficients.
void step(const Mat& a,Mat& b,int pair,int d){
 int i=1<<(3-pair/10),j=1<<(3-pair%10);
 for(int u=0;u<8;++u){
  if((u&i)&&(u&j))continue;
  for(int v=0;v<8;++v)for(int k=0;k<=d;++k){
    G x=a.e[u][v][k];
    if(u&i)b.e[u][v][k+1]={2*x.a,2*x.b};
    else {G y=a.e[u^j][v][k];
       b.e[u][v][k]={x.a-x.b+y.a+y.b,x.a+x.b+y.b-y.a};}
  }
 }
}
pair<int,int> masks(const Mat& m,int d){
 int supp=0,mono=0;
 for(int u=0;u<8;u++){
  for(int v=0;v<8;v++){
   int f=0;
   for(int k=0;k<=d;++k)if(m.e[u][v][k].a||m.e[u][v][k].b)f++;
   if(f)supp|=1<<u;
   if(f==1){mono|=1<<u;break;}
  }
 }
 return {supp,mono};
}
int zeros(int mask){return !(mask&0xf0)+!(mask&0xcc)+!(mask&0xaa);}

#ifdef SECOND
constexpr int64_t P=20021, J=3823;
#else
constexpr int64_t P=65537, J=256;
#endif
constexpr bool prime(int64_t n) {
    for(int64_t j=2;j*j<=n;j++) if(n%j==0) return false;
    return n>=2;
}
static_assert(prime(P));
#ifdef NDEBUG
#error "This checker needs assertions."
#endif
static_assert((1+J*J)%P==0);
using Poly=std::array<int64_t,11>;
int64_t mod(int64_t x){return (x%P+P)%P;}
int64_t inv(int64_t a){
  assert(a);int64_t s=1;
  for(int n=P-2;n;n>>=1){if(n&1)s=s*a%P;a=a*a%P;}
  return s;
}
int deg(const Poly& f){for(int i=10;i>=0;i--)if(f[i])return i;return -1;}
Poly gcd_poly(Poly a,Poly b){
  int t;
  while((t=deg(b))>=0){
    int64_t v=inv(b[t]);int l;
    while((l=deg(a))>=t){
       auto c=a[l]*v%P;
       for(int i=0;i<=t;i++)a[i+l-t]=mod(a[i+l-t]-b[i]*c);
    }
    swap(a,b);
  }
  return a;
}
// A nonzero-root witness for this word and choice of target.
// For zero wires mask, require a nonzero matrix. For any other mask,
// restrict to rows carrying 1 on at least one requested wire.
// Strip each entry's leading z power. If one degree survives reduction
// and the reduced entries have gcd 1 up to units, the characteristic-zero
// entries cannot have a common nonzero complex root (Gauss's lemma).
bool witness(const Mat& m,int d,int subset){
   bool kept=false;
   Poly gcd{};
   for(int u=0;u<8;u++)if(!subset||(u&subset))for(int v=0;v<8;v++){
      int lo=-1,hi=-1; Poly g{};
      for(int k=0;k<=d;k++){
        G a=m.e[u][v][k]; if(!a.a&&!a.b) continue;
        if(lo<0)lo=k;
        hi=k;
        g[k-lo]=mod(a.a+J*a.b);
      }
      if(lo<0)continue;
      kept|=(deg(g)==hi-lo);
      gcd=gcd_poly(gcd,g);
      if(kept&&deg(gcd)==0)return true;
   }
   return false;
}

void traverse(const Mat& m,int d,string path){
 seen[d]++;
 auto sm=masks(m,d);int z=zeros(sm.second);
 if(sm.first!=sm.second)minor[d]++;
 if(sm.second!=0)monos[d]++;
 if((d<5&&z>0)||(d<7&&z>1)||!sm.second){
   // The three masks for singletons, three for two wires and
   // the whole matrix, checking only the hardest required level.
   bool ok=true;
   if(d<=4){for(int k:{1,2,4})ok &= witness(m,d,k);}
   else if(d<=6){for(int k:{3,5,6})ok &= witness(m,d,k);}
   else ok = witness(m,d,0);
   if(!ok){
      if(miss[d]<2)cout<<"unresolved "<<path<<" support "<<sm.first<<" monomial "<<sm.second<<'\n';
      ++miss[d];
   }
   ++detailed[d];
 }
 if(d==9)return;
 for(int ij:names){
  if(!d&&ij!=12)continue;
  Mat child;
  step(m,child,ij,d);
  traverse(child,d+1,path+to_string(ij)+" ");
 }
}
void upper(const Mat& I,initializer_list<int> seq,int need){
 Mat x=I;int d=0;
 for(int ij:seq){Mat y;step(x,y,ij,d++);x=y;}
 int mask=masks(x,d).first;
 cout<<"witness length "<<d<<" possible row mask "<<mask<<'\n';
 assert(mask==need);
}
int main(){
 cout<<"prime "<<P<<" image of i "<<J<<"\n";
 Mat I;for(int i=0;i<8;i++)I.e[i][i][0].a=1;
 upper(I,{12,13,23,23,13},15);
 upper(I,{12,13,23,23,13,13,23},3);
 upper(I,{12,31,23,23,31,21,32,32,21,13},0);
 traverse(I,0,"");
 cout<<"depth fixed_first any_monomial some_nonmono_rows gcd_checked unresolved\n";
 long long n=1,total=0,hard=0;
 for(int d=0;d<=9;d++){
  cout<<d<<' '<<seen[d]<<' '<<monos[d]<<' '<<minor[d]<<' '<<detailed[d]<<' '<<miss[d]<<'\n';
  assert(seen[d]==n && miss[d]==0);
  total+=seen[d]; hard+=detailed[d];
  if(d>=1)n*=6;
 }
 cout<<"PASS words "<<total<<" gcd_checked "<<hard<<" unresolved 0\n";
 assert(total==2015540 && hard==28660);
}
