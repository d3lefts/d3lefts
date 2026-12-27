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
let instances=0, pairChecks=0, rankChecks=0, strict=0, exact=0, witnessChecks=0;
for(let trial=0;trial<360;trial++){
  const N=8+rnd(4),q=1+rnd(4),t=q-1,n=N-t;
  const D=t+rnd(N-t-3),s=rnd(D+1),k=1+rnd(n-1);
  let blocks=[],E=[],idx=D;
  while(idx<N){let len=1+rnd(Math.min(3,N-idx)),R=((1<<len)-1)<<idx;idx+=len;
    blocks.push(R>>t);E.push(sample(D,s)|R);}
  const X=masks(n,k),rows=E.flatMap(U=>wedgeRows(n,k,blade(N,q,U)));
  const dim=X.length-rank(rows,X.length),a=Math.max(s-t,0);
  const allTouch=X.filter(z=>blocks.every(R=>z&R)).length;
  const bound=choose(n,k)-choose(n-a,k)+allTouch;
  check(dim<=bound,"constrained rank bound");
  if(dim===bound)exact++;else strict++;
  for(let j=0;j<24;j++){
    // Conditional on each blade's rank, compare wedge to threshold
    // when both supports have >=q-1 elements.
    const A=sample(N,t+rnd(N-t+1)),B=sample(N,t+rnd(N-t+1));
    check((mul(blade(N,q,A),blade(N,q,B)).size===0)===(pc(A&B)>=q),"threshold wedge");
    pairChecks++;
  }
  instances++;rankChecks++;
}
// Literal minimal low-price subfamilies, with arbitrary mandatory rows.
for(let trial=0;trial<250;trial++){
  const N=7+rnd(3),q=1+rnd(3),t=q-1,n=N-t;
  const h=q+1, all=Array.from({length:1<<N},(_,j)=>j);
  const raw=[...new Set(Array.from({length:8+rnd(12)},()=>sample(N,h+rnd(N-h+1))))];
  const price=F=>F.length?Math.min(...all.filter(x=>F.every(e=>pc(x&e)>=q)).map(pc)):0;
  const C=price(raw),K=C-1,k=K-t;
  const F=raw.slice(0,1+rnd(Math.min(3,raw.length))), G=raw.filter(e=>!F.includes(e));
  for(let i=G.length-1;i>=0;i--){const trial=G.filter((_,j)=>j!==i);if(price(F.concat(trial))===C)G.splice(i,1);}
  if(!G.length)continue;
  const X=masks(n,k),Y=masks(N,K),vectors=[];
  for(const e of G){const u=Y.find(x=>pc(x&e)<q&&F.concat(G.filter(z=>z!==e)).every(z=>pc(x&z)>=q));
    check(u!==undefined,"private witness absent");const v=blade(N,q,u);
    check(mul(v,blade(N,q,e)).size>0,"own nonzero");
    for(const z of F.concat(G.filter(z=>z!==e)))check(mul(v,blade(N,q,z)).size===0,"cross zero");
    vectors.push(X.map(x=>v.get(x)||0));witnessChecks++;
  }
  check(rank(vectors,X.length)===G.length,"private blades independent");
}
console.log(JSON.stringify({instances,pairChecks,rankChecks,exact,strict,witnessChecks,prime:P}));
