// Author-side finite exact checks, not a non-author audit. Run: node research/nightfall/check_task_relative_duality.cjs
()=>{
const pop=x=>{let n=0;while(x){n++;x&=x-1}return n},dot=(a,b)=>pop(a&b)%2;
const pure=L=>{let R=[1];for(let i=0;i<L;i++){let s=1<<i;R=R.flatMap(x=>[x,x<<s,x|(x<<s)])}return R};
const balls=(R,t)=>{let B=new Set([0]);for(let j=0;j<t;j++)B=new Set([...B,...Array.from(B).flatMap(x=>R.map(y=>x^y))]);return B};
const B=balls(pure(4),5),M=65536,miss=Array.from({length:M},(_,x)=>x).filter(x=>!B.has(x));
if(B.size!==65512||miss.length!==24)throw Error("rank counts");
const u=27581,v=48598,a=58602,b=57980;
if([u,v,u^v].some(x=>B.has(x)))throw Error("upper");
let count=0;for(let x=0;x<M;x++)if(!dot(a,x)&&!dot(b,x)){if(!B.has(x))throw Error("lower");count++}
if(count!==16384)throw Error("dimension");
const subspaces=n=>{let out=[[0]],seen=new Set(["0"]);for(let j=0;j<out.length;j++)for(let a=1;a<1<<n;a++){let W=out[j];if(W.includes(a))continue;let U=W.concat(W.map(x=>x^a)).sort((x,y)=>x-y);let key=U.join(",");if(!seen.has(key)){seen.add(key);out.push(U)}}return out};
let profiles=0,walsh=0,robust=0,classic=0;
for(let n=0;n<=3;n++){
let N=1<<n;for(let mask=0;mask<1<<(N-1);mask++){let R=Array.from({length:N-1},(_,i)=>i+1).filter((x,i)=>(mask>>i)&1);for(let t=0;t<=n;t++){let ball=balls(R,t);for(let W of subspaces(n)){
let slices=Array.from({length:N},(_,z)=>W.filter(x=>ball.has(x^z)));let m=Math.max(...slices.map(s=>s.length)),idx=slices.findIndex(s=>s.length===m),S=slices[idx];if(!m)throw Error("empty");
let reps=[];let seen=new Set();for(let y=0;y<N;y++){let key=W.map(x=>dot(x,y)).join("");if(!seen.has(key)){seen.add(key);reps.push(y)}}if(reps.length!==W.length)throw Error("dual");
let sum=0;for(let y of reps){let v=S.reduce((q,x)=>q+(dot(x,y)?-1:1),0);sum+=v*v;walsh++}if(sum!==W.length*m)throw Error("Walsh");
let row=Array(W.length).fill(0),success=0;let p=m<W.length?3:1,q=m<W.length?1:0; // rational weights per successful/failed displacement
for(let z of W)for(let i=0;i<W.length;i++){let x=W[i],good=ball.has(x^z^idx),weight=good?p:q;row[i]+=weight;if(good)success+=weight}
let den=p*m+q*(W.length-m);if(row.some(x=>x!==den)||success!==W.length*p*m)throw Error("generation");robust++;
let best=0;for(let sel=0;sel<1<<R.length;sel++){if(pop(sel)>t)continue;let S=new Set([0]);for(let i=0;i<R.length;i++)if((sel>>i)&1)S=new Set([...S,...Array.from(S,x=>x^R[i])]);best=Math.max(best,W.filter(x=>S.has(x)).length)}
if(best>m)throw Error("classical dimension exceeds quantum slice");classic++;profiles++;
}}}}
let shift=1;let missing=new Set(miss);while(miss.some(x=>missing.has(x^shift)))shift++;if(!shift||shift>=M)throw Error("no cover");
return {rank6:miss,shadowUpper:[u,v,u^v],shadowLowerNormals:[a,b],lowerSubspaceSize:count,seedCoverShift:shift,profiles,walsh,robust,classic,status:"PASS"};
}
console.log(JSON.stringify(check(),null,2));
