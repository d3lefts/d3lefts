#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int x[243][5], D[243][10],wd[90],val[243],R,sz,N,t[90],K;
int mark[6],capacity,orbit;ll cnt,term;
vector<int> choices,box;
bool findpack(vector<int>&q,int u,int a,int l){
 if(!l)return true;
 
 for(int j=a;j<(int)q.size();j++)if(!(q[j]&u)){
   
   if(findpack(q,q[j]|u,j+1,l-1))return true;
 }
 return false;
}
void leaf(){
 term++;
 vector<int> a=choices;sort(a.begin(),a.end());
 assert((int)a.size()==17-sz);
 for(int w:a)cerr<<w<<" ";
 cerr<<-orbit<<"\n";
 vector<int> q;
 for(int k:box){
   int z=0;
   for(int j=0;j<(int)choices.size();j++)if(D[choices[j]][k/9]==k)z|=1<<j;
   assert(__builtin_popcount(z)>=2);
   q.push_back(z);
 }
 sort(q.begin(),q.end(),[](int a,int b){int u=__builtin_popcount(a)-__builtin_popcount(b);return u?u<0:a<b;});
 q.erase(unique(q.begin(),q.end()),q.end());
 if(!findpack(q,0,0,10-sz)){
   cout<<"FAIL "<<sz<<" "<<term<<" ";for(int w:choices)cout<<w<<" ";cout<<endl;exit(1);
 }
}
void go(const vector<int>&can,int left,int budget){
 cnt++;
 if(left==0){for(int j:box)if(t[j]<2)return;leaf();return;}
 int num[90]={};vector<int> m;
 for(int w:can)if(val[w]<=budget){
    int c=val[w];
    for(int v:D[w])if(t[v]>=2)c+=wd[v];
    if(c<=budget){m.push_back(w); for(int v:D[w])num[v]++;}
 }
 if(m.size()<(size_t)left)return;
 int low=1000,use=-1;
 for(int k:box)if(t[k]<2){
    int a=num[k]-(2-t[k]);
    if(a<0)return;
    if(a<low){low=a;use=k;}
 }
 if(use<0){
   for(int i=0;i+left<=(int)m.size();i++){
       int w=m[i];choices.push_back(w);
       for(int v:D[w])++t[v];
       go(vector<int>(m.begin()+i+1,m.end()),left-1,budget-capacity);
       for(int v:D[w])--t[v];
       choices.pop_back();
   }
   return;
 }
 auto f=stable_partition(m.begin(),m.end(),[&](int w){return D[w][use/9]==use;});
 int h=f-m.begin();
 int k=2-t[use];
 for(int i=0;i<=h-k;i++){
    int v=m[i],b=budget-val[v];
    for(int a:D[v])if(t[a]++>=2)b-=wd[a];
    choices.push_back(v);go(vector<int>(m.begin()+i+1,m.end()),left-1,b);
    choices.pop_back();for(int a:D[v])t[a]--;
 }
}
int main(){
 for(int w=0;w<243;w++){
  int a=w;
  for(int j=4;j>=0;j--){x[w][j]=a%3;a/=3;}
  int t=0;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
    D[w][t]=9*t+3*x[w][i]+x[w][j]; t++;
  }
 }
 while(cin>>sz){ ++orbit;
    box.clear();memset(wd,0,sizeof(wd)); vector<int> cand;
    for(int j=0;j<sz;j++)cin>>mark[j];
    int sum=0;for(int t=0;t<90;t++){
       bool good=true;for(int j=0;j<sz;j++)if(D[mark[j]][t/9]==t)good=false;
       if(good){box.push_back(t);cin>>wd[t];assert(cin&&wd[t]>=0&&wd[t]<=20000);sum+=wd[t];}
    }
    int cap=0;for(int w=0;w<243;w++){
        int a=0;for(int v:D[w])a+=wd[v];
        val[w]=a;cap=max(cap,a);
    }
    capacity=cap;int budget=(17-sz)*cap-2*sum;for(int w=0;w<243;w++){
        val[w]=cap-val[w];if(val[w]<=budget&&find(mark,mark+sz,w)==mark+sz)cand.push_back(w);
    }
    cnt=term=0;
    if(budget>=0)go(cand,17-sz,budget);
    cout<<sz<<" "<<budget<<" "<<cnt<<" "<<term<<endl;
 }
}
