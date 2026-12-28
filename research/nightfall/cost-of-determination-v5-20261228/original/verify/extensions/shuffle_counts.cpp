// Independent test of the edge and walk counts in section 26.
// Generate windows by inserting the largest digit. Match that digit
// with an earlier (increasing) or later (decreasing) partner.
// All shorter even permutation matchability decisions are tabulated.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
using Counts = unsigned __int128;
int fact[11];
int encode(const string& w){
 int h=0;for(int i=0;i<(int)w.size();++i){
   int a=0;for(int j=0;j<i;++j)a+=(w[j]<w[i]); h=h*(i+1)+a;
 }
 return h;
}
struct Arc{int from,to;string digits;};
vector<Arc> arcs;
vector<unsigned char> table[11];
int width;
void visit(const string& w){
 if((int)w.size()==width){
   int mi=int(w.find(char(width-1))),flags=0;
   string b=w;b.erase(mi,1);
   for(int j=0;j<width-1 && flags<3;++j){
     int bit=j<mi?1:2;
     if(flags&bit)continue;
     string s=b;s.erase(j,1);
     flags|=table[width-2][encode(s)]&bit;
   }
   if(width<10)table[width][encode(w)]=flags;
   if(!flags && width>=8)arcs.push_back({encode(w.substr(0,width-1)),encode(w.substr(1)),w});
   return;
 }
 for(int j=0;j<=(int)w.size();j++){
   string v=w;v.insert(v.begin()+j,char(w.size()));visit(v);
 }
}
// An independent path test. Build walks backwards using nonzero prefixes.
// Use masks for all positions below a position. For a t-subset, a bit
// per position pair encodes its relative order, if every pair is known.
#include <array>
using Mask=uint32_t;
using Order=array<Mask,31>;
const Mask one=1;
struct Parts {
 Mask seen=0;
 vector<Mask> sets;
 bool partition(Mask todo) const {
   if(todo==0)return true;
   Mask all=0;
   for(auto m:sets)if((m&todo)==m)all|=m;
   if(all!=todo)return false;
   Mask u=one<<(31-__builtin_clz(todo));
   for(auto m:sets)if((m&u) && (m&todo)==m && partition(todo^m))return true;
   return false;
 }
};
bool test(const Order& less, int start,int k,int t){
 int pos[16],length=k*t,limit=start+length;
 Parts parts[64];  // t <= 4
 Mask full=((one<<length)-1)<<start;
 auto enumerate=[&](auto&& self,int j,int p,int key,Mask m)->bool{
    if(j==t){
       Parts& group=parts[key];
       group.seen|=m;
       group.sets.push_back(m);
       return false;
    }
    for(int v=p;v<=limit-(t-j);v++){
      int y=key;
      for(int a=0;a<j;a++){
         if((less[v]>>pos[a])&1)y=y*2+1;
         else if((less[pos[a]]>>v)&1)y=y*2;
         else {y=-1;break;}
      }
      if(y<0)continue;
      pos[j]=v;
      if(self(self,j+1,v+1,y,m|(one<<v)))return true;
    }
    return false;
 };
 if(t>4)throw runtime_error("t too large");
 enumerate(enumerate,0,start,0,0);
 for(auto& group:parts)if(group.seen==full && group.sets.size()>=size_t(k) && group.partition(full))return true;
 return false;
}
bool avoider(const vector<int>& a,int k){
 // Complete input. Process any length using dynamic pattern buckets.
 int n=a.size();
 for(int t=2;t<=n/k;t++)for(int w=0;w<=n-t*k;w++){
    int stop=w+t*k;
    vector<Parts> groups(fact[t]);
    const Mask full=((one<<(t*k))-1)<<w;
    auto choose=[&](auto&& self,int p,string s,Mask m)->void{
      if(int(s.size())==t){
        Parts& bucket=groups[encode(s)];bucket.seen|=m;bucket.sets.push_back(m);return;
      }
      for(int i=p;i<=stop-t+int(s.size());++i)
         self(self,i+1,s+char(a[i]),m|(one<<i));
    };
    choose(choose,w,"",0);
    for(auto& g:groups)if(g.seen==full && g.partition(full))return false;
 }
 return true;
}
void audit_walks(int n,const vector<vector<char>>& possible){
 int k=width/2,steps=n-width+1;
 vector<vector<int>> ends(fact[width-1]);
 for(int i=0;i<int(arcs.size());++i)ends[arcs[i].to].push_back(i);
 int direct=0,indirect=0,quad=0;
 auto matches=[&](const Order& a,int t)->bool{
    for(int i=0;i<=n-k*t;i++)if(test(a,i,k,t))return true;
    return false;
 };
 auto walk=[&](auto&& self,int step,int v,Order less)->void{
   if(step){
     int s=step-1;
     for(int i:ends[v]){
        const auto& a=arcs[i];if(!possible[s][a.from])continue;
        Order l=less;
        // At the last window, fill the whole comparison pattern.
        // Earlier windows only add comparisons with their first digit.
        for(int x=0;x<(step==steps ? width-1 : 1);x++)
          for(int y=x+1;y<width;y++){
              int lo=x+s,hi=y+s;
              if(a.digits[x]>a.digits[y])swap(lo,hi);
              l[hi]|=one<<lo;
          }
        self(self,s,a.from,l);
     }
   }else{
     if(matches(less,3)){++direct;return;}
     Order before;
     do{
        before=less;
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if((less[i]>>j)&1)less[i]|=less[j];
     }while(less!=before);
     if(matches(less,3)){++indirect;return;}
     if(matches(less,4)){++quad;return;}
     throw runtime_error("walk with no partition");
   }
 };
 for(int v=0;v<fact[width-1];v++)if(possible[steps][v])walk(walk,steps,v,Order{});
 const vector<int> a={1,17,2,4,16,15,14,8,9,10,11,12,7,6,5,13,18,3,19};
 const vector<int> b={1,26,2,25,24,10,11,12,13,23,22,16,15,14,9,17,18,19,20,21,8,7,6,5,27,28,29,4,30,3};
 if(!avoider(k==4?a:b,k))throw runtime_error("invalid lower witness");
 if(direct!=(k==4?302:107472)||indirect!=0||quad!=(k==4?0:8))
    throw runtime_error("tally mismatch");
 cout<<"direct triples="<<direct<<" triples after closure="<<indirect<<" quadruples after closure="<<quad<<" lower witness length="<<n-1<<" PASS\n";
}

int main(){
 fact[0]=1;for(int j=1;j<=10;j++)fact[j]=j*fact[j-1];
 table[0]={3};
 for(width=2;width<=10;width+=2){
   if(width<10)table[width].resize(fact[width]);
   arcs.clear();visit("");
   if(width<8)continue;
   int v=fact[width-1],target=width==8?20:31;
   vector<Counts> count(v,1);
   vector<vector<char>> possible(1,vector<char>(v,1));
   Counts total=0;int last=0;
   for(int i=1;i<=50;i++){
      vector<Counts> next(v,0);
      for(const auto& a:arcs) next[a.to]+=count[a.from];
      count.swap(next);
      if(i<=target-width+1){possible.emplace_back(v);for(int j=0;j<v;++j) possible.back()[j]=bool(count[j]);}
      Counts sum=0;for(auto t:count)sum+=t;
      if(i==target-width+1)total=sum;
      if(!sum){last=width+i-1;break;}
   }
   if(arcs.size()!=(width==8?2632:132764) || total!=(width==8?302:107480) || last!=(width==8?26:44))
      throw runtime_error("unexpected count");
   cout<<"k="<<width/2<<" edges="<<arcs.size()<<" walks="<<(unsigned long long)total
       <<" first length without pair-only walk="<<last<<"\n";
   audit_walks(target,possible);
 }
}
