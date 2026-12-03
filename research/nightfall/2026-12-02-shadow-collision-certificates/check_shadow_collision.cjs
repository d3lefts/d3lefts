// Exact integer-valued IEEE-754 arithmetic (all transform entries safely below 2^53); independent author-side implementation. Run: node check_shadow_collision.cjs
function checkShadowCollision(){
  const N=65536, pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
  let R=[1];for(let j=0;j<4;j++){let d=1<<j;R=R.flatMap(x=>[x,x<<d,x|(x<<d)])}
  if(new Set(R).size!==81)throw Error("pure menu");
  const rank=new Int8Array(N).fill(-1),queue=[0];rank[0]=0;
  for(let i=0;i<queue.length;i++){let x=queue[i];for(let v of R){let y=x^v;if(rank[y]<0){rank[y]=rank[x]+1;queue.push(y)}}}
  const balls=Array.from({length:7},(_,k)=>rank.reduce((s,x)=>s+(x<=k),0));
  if(queue.length!==N||balls.join(",")!=="1,82,2350,24094,61624,65512,65536")throw Error("rank counts");
  const maps=[];for(let j=0;j<4;j++){let d=1<<j,hi=0;for(let i=0;i<16;i++)if(i&d)hi|=1<<i;let lo=65535^hi;maps.push(x=>((x&hi)>>d)|((x&lo)<<d),x=>x^((x&hi)>>d))}
  for(let j=0;j<3;j++){let p=Array.from({length:16},(_,i)=>(((i>>j)^(i>>(j+1)))&1)?i^((1<<j)|(1<<(j+1))):i);maps.push(x=>p.reduce((s,v,i)=>s|(((x>>i)&1)<<v),0))}
  const O=new Map(),seen=new Uint8Array(N);
  for(let x=0;x<N;x++){if(seen[x])continue;let Q=[x];seen[x]=1;for(let j=0;j<Q.length;j++)for(let f of maps){let y=f(Q[j]);if(!seen[y]){seen[y]=1;Q.push(y)}}if(Q.some(y=>rank[y]!==rank[x]))throw Error("orbit rank");O.set(x,Q)}
  if(O.size!==30)throw Error("orbits");
  const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
  const cases=[
    {k:3,D:1,weights:[[1,23],[6,24],[24,48],[384,12],[386,10],[406,10]],basis:[0xbb0b,0xfac8,0xcb0c,0x20b2,0xdc63,0x0869],hist:[0,0,0,0,51,12,0],scale:15552,total:128},
    {k:4,D:41,weights:[[1,243],[107,36]],basis:[0xb66d,0x0bb6],hist:[0,0,0,0,0,2,1],scale:1296,total:320}
  ];
  const out=[];
  for(let c of cases){
    let scale=c.weights.reduce((s,[a,z])=>lcm(s,O.get(a).length),1);
    if(scale!==c.scale)throw Error("scale");
    let F=new Float64Array(N);F[0]=c.D*scale;
    for(let [a,z] of c.weights){let Q=O.get(a);let w=z*scale/Q.length;if(!Number.isSafeInteger(w)||w<0)throw Error("weight");for(let x of Q)F[x]=w}
    let W=F.slice();for(let h=1;h<N;h*=2)for(let i=0;i<N;i+=2*h)for(let j=i;j<i+h;j++){let a=W[j],b=W[j+h];W[j]=a+b;W[j+h]=a-b}
    let max=-Infinity,checks=0;for(let x=0;x<N;x++){if(!Number.isSafeInteger(W[x]))throw Error("not exact");if(rank[x]>c.k){max=Math.max(max,W[x]);checks++}}
    if(max!==0||W[0]!==c.total*scale)throw Error("Walsh certificate");
    for(let u of O.keys()){let v=0;for(let x=0;x<N;x++)if(F[x])v+=(pop(x&u)%2?-1:1)*F[x];if(v!==W[u])throw Error("direct Walsh mismatch")}
    let H=[0];for(let v of c.basis)H=H.concat(H.map(x=>x^v));if(new Set(H).size!==2**c.basis.length)throw Error("basis dependent");
    let hist=Array(7).fill(0);for(let x of H.slice(1)){if(rank[x]<=c.k)throw Error("not avoiding");hist[rank[x]]++}if(hist.join(",")!==c.hist.join(","))throw Error("hist");
    let numerator=c.total,denominator=N*c.D,d=gcd(numerator,denominator);out.push({k:c.k,scale,excluded:checks,max_outside_scaled:max,walsh_zero:c.total,collision_cap:[numerator/d,denominator/d],lower_bits:Math.log2(denominator/numerator),upper_bits:16-c.basis.length,avoiding_nonzero_rank_histogram:hist,direct_walsh_checks:O.size});
  }
  return {rank_balls:balls,orbits:O.size,results:out,status:"PASS"};
}
console.log(JSON.stringify(checkShadowCollision(),null,2));
