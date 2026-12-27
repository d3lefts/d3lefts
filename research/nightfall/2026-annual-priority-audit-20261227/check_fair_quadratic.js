// Run with node. Exact small fair-cube check of max I_i >= Var^2/32.
let cases=0, constant=0, violations=0;
for(let n=1;n<=4;n++){
 const columns=Array.from({length:1<<n},(_,x)=>x).filter(x=>x&&((x&(x-1))===0||((x&(x-1))&((x&(x-1))-1))===0));
 for(let code=0;code<3**columns.length;code++){
  let k=code, c=columns.map(()=>{const a=k%3-1;k=Math.floor(k/3);return a;});
  let V=c.reduce((s,x)=>s+x*x,0), I=0;
  for(let i=0;i<n;i++)I=Math.max(I,c.reduce((s,x,j)=>s+((columns[j]&(1<<i))?x*x:0),0));
  let lo=Infinity,hi=-Infinity;
  for(let z=0;z<(1<<n);z++){let v=0;for(let j=0;j<c.length;j++){let p=z&columns[j],sgn=1;while(p){p&=p-1;sgn=-sgn;}v+=sgn*c[j];}lo=Math.min(lo,v);hi=Math.max(hi,v);}
  if(hi===lo)constant++;
  else if(8*I*(hi-lo)**2<V**2)violations++;
  cases++;
 }
}
if(violations)throw Error("bound violated");
console.log(JSON.stringify({cases,constant,violations}));
