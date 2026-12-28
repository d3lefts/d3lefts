'use strict';
function choose(n,k){if(k<0||k>n)return 0n;let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n-i+1)/BigInt(i);return b;}
function cmp(a,b){return a[0]*b[1]-b[0]*a[1];}
const cases=[{p:13,a:16,m:3,lower:200359161n,expected:200359978n},{p:14,a:14,m:2,lower:235714740n,expected:235717681n}];
let layers=0;
for(const {p,a,m,lower} of cases){
 for(let k=0;k<=32-p;k++)for(let j=1;j<=32;j++)if(k+p<=j*p){
  if(k===a&&j===m)continue;
  if(cmp([choose(32,k),BigInt(j)],[lower,1n])>=0n)throw Error("capacity not excluded");
  layers++;
 }
}
let patterns=0;
for(let t=0;t<=5;t++)for(let x=0;x<=10-2*t;x++)for(let y=0;y<=10-2*t-x;y++){
 const z=10-2*t-x-y;
 const singles=[14-t-x-y,14-t-x-z,14-t-y-z];
 if(singles.some(s=>s<1))throw Error("no private label");
 if(singles.reduce((a,b)=>a+b,0)+x+y+z+t!==32)throw Error("union");
 const pairOverlap=[x+t,y+t,z+t];
 let D=3n*choose(18,16);
 for(const o of pairOverlap)D-=choose(32-(28-o),16);
 D+=choose(0,16);
 if(D!==459n)throw Error("wrong miss count");
 if((choose(32,16)-D+3n)/3n!==200359978n)throw Error("wrong ratio");
 patterns++;
}
if((choose(32,14)-2n*choose(16,14)+2n)/2n!==235717681n)throw Error("two-row ratio");
console.log(JSON.stringify({layers,patterns,maximum_p13:200359978,maximum_p14:235717681}));
