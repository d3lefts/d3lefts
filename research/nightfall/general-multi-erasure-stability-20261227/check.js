"use strict";
// Exact finite-field controls for the constrained exterior-algebra rank lemma.
// Run: node check.js. Modular integers, no floating point linear algebra.
const P=1009;
const mod=x=>((x%P)+P)%P;
function inv(x){let y=1,b=mod(x),e=P-2;if(!b)throw Error("zero inverse");while(e){if(e&1)y=mod(y*b);b=mod(b*b);e>>=1;}return y;}
function pow(x,e){let y=1;while(e--)y=mod(y*x);return y;}
const check=(x,m)=>{if(!x)throw Error(m);};
function pc(x){let c=0;while(x){x&=x-1;c++;}return c;}
function masks(n,k){return Array.from({length:1<<n},(_,i)=>i).filter(i=>pc(i)===k);}
function bits(x){let z=[];for(let i=0;x;i++,x>>=1)if(x&1)z.push(i);return z;}
function rank(rows,n){const B=[];let r=0;for(const src of rows){let a=src.slice();for(let i=0;i<n;i++){if(!a[i])continue;if(B[i]){const c=a[i];for(let j=i;j<n;j++)a[j]=mod(a[j]-c*B[i][j]);}else{const c=inv(a[i]);for(let j=i;j<n;j++)a[j]=mod(a[j]*c);B[i]=a;r++;break;}}}return r;}
function supportBasis(N,q,U){const labels=bits(U),t=q-1,n=N-t;
  if(labels.length<=t)return [];
  const piv=labels.slice(0,t), free=labels.slice(t), a=piv.map((_,j)=>labels.map(i=>pow(i+1,j)));
  for(let i=0;i<t;i++){let c=inv(a[i][i]);a[i]=a[i].map(v=>mod(v*c));for(let j=0;j<t;j++)if(j!==i){c=a[j][i];a[j]=a[j].map((v,l)=>mod(v-c*a[i][l]));}}
  return free.map((f,j)=>{let x=Array(n).fill(0);if(f>=t)x[f-t]=1;for(let i=0;i<t;i++)if(piv[i]>=t)x[piv[i]-t]=mod(-a[i][t+j]);return x;});
}
function sign(a,b){let c=0;for(const i of bits(a))c+=pc(b&((1<<i)-1));return c%2?-1:1;}
function mul(A,B){let C=new Map();for(const [a,x] of A)for(const [b,y] of B)if(!(a&b)){let c=a|b;C.set(c,mod((C.get(c)||0)+sign(a,b)*x*y));}return new Map([...C].filter(([,v])=>v));}
function blade(N,q,U){let z=new Map([[0,1]]);for(const v of supportBasis(N,q,U))z=mul(z,new Map(v.flatMap((x,i)=>x?[[1<<i,x]]:[])));check(z.size>0,"zero blade");return z;}
function wedgeRows(n,k,Z){let X=masks(n,k),rows=new Map();for(let i=0;i<X.length;i++)for(const [b,c] of Z)if(!(X[i]&b)){let a=X[i]|b;if(!rows.has(a))rows.set(a,Array(X.length).fill(0));rows.get(a)[i]=mod(sign(X[i],b)*c);}return [...rows.values()];}
let seed=20261227;
function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
function sample(n,k){let r=0;while(pc(r)<k)r|=1<<rnd(n);return r;}
function choose(n,k){if(k<0||k>n)return 0;let r=1;for(let j=1;j<=k;j++)r=r*(n-j+1)/j;return Math.round(r);}

let dimChecks=0, pairChecks=0, strictGapCases=0, repairChecks=0, exactDim=0;
// Independent finite-field audit: actual stacked wedge-map kernels vs
// the paired-core improvement, with distinct-core pairs of disjoint residuals.
for(let trial=0;trial<300;trial++){
 const N=9+rnd(3), q=1+rnd(3), t=q-1, n=N-t;
 const D=q+1+rnd(N-q-3), s=q+rnd(D-q), a=s-t, d=D-t, k=1+rnd(n-1);
 let blocks=[], E=[], cores=[], idx=D;
 while(idx<N){
  const len=1+rnd(Math.min(2,N-idx)), R=((1<<len)-1)<<idx;idx+=len;
  let S=sample(D,s);
  if(cores.length%2)while(S===cores.at(-1)) S=sample(D,s);
  blocks.push(R>>t);cores.push(S);E.push(S|R);
 }
 const pairs=[];for(let i=0;i+1<blocks.length;i+=2)pairs.push([i,i+1]);
 const X=masks(n,k), rows=E.flatMap(U=>wedgeRows(n,k,blade(N,q,U)));
 const dim=X.length-rank(rows,X.length);
 let cap=choose(n,k)-choose(n-a,k), allTouch=0, extra=0, totalGap=choose(n-a-1,k-1);
 const outsideN=n-d;
 for(let J=0;J<(1<<outsideN);J++){
  const j=J<<d,l=k-pc(J);
  if(blocks.every(R=>j&R))allTouch+=choose(d,l);
  if(pairs.some(([i,jj])=>!(j&blocks[i])&&!(j&blocks[jj])))extra+=choose(d-a-1,l-1);
 }
 check(dim<=cap+allTouch-extra,"paired core capacity");
 check(extra<=totalGap,"vandermonde gap");
 if(extra>0)strictGapCases++;
 if(dim===cap+allTouch-extra)exactDim++;
 // Exact dimension formula for the intersection of two core ideals.
 for(const [i,j] of pairs){
  const rows2=[...wedgeRows(d,Math.min(k,d),blade(D,q,cores[i])),...wedgeRows(d,Math.min(k,d),blade(D,q,cores[j]))];
  const l=Math.min(k,d), dim2=choose(d,l)-rank(rows2,choose(d,l)), bdim=Math.max(pc(cores[i]&cores[j])-t,0);
  check(dim2===choose(d,l)-2*choose(d-a,l)+choose(d-2*a+bdim,l),"intersection formula");
  pairChecks++;
 }
 dimChecks++;
}
function feasible(N,rows,h){let best=N;for(let x=0;x<(1<<N);x++)if(pc(x)<best&&rows.every(r=>pc(r&x)>=h))best=pc(x);return rows.length?best:0;}
function matching(adj,mask){if(!mask)return 0;const bit=mask&-mask,i=bits(bit)[0],rem=mask^bit;let best=matching(adj,rem);for(const j of bits(adj[i]&rem))best=Math.max(best,1+matching(adj,rem^(1<<j)));return best;}
// Literal label repair with maximum matching in overlap graph.
for(let trial=0;trial<400;trial++){
 const N=8+rnd(3),h=2+rnd(3),s=rnd(h),D=s+rnd(Math.min(4,N-h)),dm=(1<<D)-1,b=h+rnd(3),e=h-s;
 const F=[...new Set(Array.from({length:4+rnd(8)},()=>sample(N,h+rnd(N-h+1))))].filter(E=>pc(E&dm)>=s||pc(E)>b);
 const L=F.filter(E=>pc(E)>b),small=F.filter(E=>pc(E)<=b),R=small.filter(E=>pc(E&dm)>s),exact=small.filter(E=>pc(E&dm)===s);
 const adj=exact.map((x,i)=>exact.reduce((m,y,j)=>m|((i!==j&&(x&y&~dm))?(1<<j):0),0));
 const p=matching(adj,(1<<exact.length)-1), CL=feasible(N,L,h), C=feasible(N,F,h);
 check(C<=D+CL+e*F.length-e*L.length-R.length-p,"matching repair");
 repairChecks++;
}
console.log(JSON.stringify({dimChecks,pairChecks,strictGapCases,exactDim,repairChecks,prime:P}));
