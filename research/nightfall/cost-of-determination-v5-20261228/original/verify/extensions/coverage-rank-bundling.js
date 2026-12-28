'use strict';
// Exact rational comparisons; run node check.js.
function choose(n,k){if(k<0||k>n)return 0n;let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;}
function pc(x){let z=0;while(x){x&=x-1;z++;}return z;}
function* tuples(k,arr=[]){if(!k){yield arr;return;}for(let m=1;m<=4;m++)for(let q=1;q<=m;q++)yield*tuples(k-1,[...arr,{m,q}]);}
let cases=0,sufficient=0,impossible=0,featureChecks=0,purchaseChecks=0,minInfeasibleR2=Infinity;
for(let g=1;g<=3;g++)for(const G of tuples(g)){
 const N=G.reduce((s,x)=>s+x.m,0);if(N>9)continue;
 for(let r=1;r<=Math.min(4,N);r++){
 cases++;
 const ts=G.map(x=>x.m-x.q+1), us=ts.map(t=>Math.min(r,t));
 const D=ts.reduce((a,t)=>a*BigInt(t),1n), as=ts.map((t,j)=>BigInt(t-us[j])*D/BigInt(t)), A=as.reduce((a,b)=>a+b,0n);
 if(A>=D){
 impossible++;if(r===2)minInfeasibleR2=Math.min(minInfeasibleR2,N);
 // p_j = a_j/sum(a). Cross-group missed probability is zero on all fails.
 for(let j=0;j<g;j++)for(let v=1;v<=Math.min(r,G[j].m);v++){
   if(as[j]*choose(ts[j],v)>A*choose(ts[j]-1,v))throw Error("failed miss inequality");
   featureChecks++;
 }
 }else{
 sufficient++;
 const wden=ts.map((t,j)=>choose(t,us[j])), scale=wden.reduce((a,b)=>a*b,1n);
 const weights=wden.map(d=>scale/d);let offset=0;
 const masks=G.map(x=>{let z=((1<<x.m)-1)<<offset;offset+=x.m;return z;});
 for(let S=0;S<(1<<N);S++){
  const pass=G.every((x,j)=>pc(S&masks[j])>=x.q),missed=G.reduce((a,x,j)=>a+weights[j]*choose(x.m-pc(S&masks[j]),us[j]),0n);
  if(pass!==(missed<scale))throw Error("sufficient score classification");
  purchaseChecks++;
 }
 }
 }
}
if(minInfeasibleR2!==8)throw Error("minimal rank-2 obstruction within enumerated domain");
console.log(JSON.stringify({cases,sufficient,impossible,featureChecks,purchaseChecks,minInfeasibleR2}));
