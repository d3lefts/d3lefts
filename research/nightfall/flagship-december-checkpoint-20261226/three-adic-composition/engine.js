// Ordered binary instrument on three wires. K0 is represented by 10*K0.
// A program is low trit first. A preview stops on the first click.
const Lab=(()=>{
const gname=['Always','After quiet','After click'], ctrl=['Wait','Emit 0','Emit 1'];
const codomain=Array.from({length:27},(_,i)=>i.toString(3).padStart(3,'0'));
function decode(word) {
 if(!/^[012]{3}$/.test(word))throw Error('A cell needs three trits');
 const d=word.split('').map(Number), g=(d[0]+d[1]+d[2])%3, r=[d[0],d[1],(d[2]+3-g)%3];
 const pair=r[0]===r[1]?'':String(r.indexOf(1)+1)+String(r.indexOf(2)+1);
 return {word,d,r,g,pair,gate:pair?pair[0]+' → '+pair[1]:ctrl[r[0]],condition:gname[g]};
}
function code(pair,g=0){const r=[0,0,0];r[+pair[0]-1]=1;r[+pair[1]-1]=2;r[2]=(r[2]+g)%3;return r.join('')}
const actions=codomain.map(decode);
const presets=['12 13 23 23 13','12 13 23 23 13 13 23','12 31 23 23 31 21 32 32 21 13'].map(x=>x.split(' ').map(y=>code(y)));
function push(a,[x,y,z]){return [BigInt(a)+3n*z,x,y]}
function encode(word){
 let v=[0n,0n,0n];for(let j=word.length-1;j>=0;j--){const s=word[j];for(let i=2;i>=0;i--)v=push(s[i],v)}
 return v
}
function identity(){return Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>[BigInt(i===j),0n]))}
function step(M,ij){
 const f=1<<(3-Number(ij[0])),s=1<<(3-Number(ij[1]));
 return M.map((r,i)=>r.map(([a,b],k)=>{
   if(i&f)return i&s?[0n,0n]:[-6n*a-8n*b,8n*a-6n*b];
   const [c,d]=M[i^s][k];return [5n*(a-b+c+d),5n*(a+b+d-c)]
 }))
}
function gcd(m,n){while(n){[m,n]=[n,m%n]}return m}
function trace(word){
 let matrix=identity(),cost=0,emit='',dead=false;
 const transcript=[];
 for(const w of word){
   const a=decode(w);
   if(dead||a.g===2){transcript.push(dead?'end':'skip');continue}
   if(a.pair){matrix=step(matrix,a.pair);cost++;dead=!matrix.some(r=>r.some(([u,v])=>u||v))}
   else if(a.r[0]!==0){emit+=a.r[0]-1}
   transcript.push(a.gate);
 }
 const norm=matrix.map(row=>row.reduce((x,[a,b])=>x+a*a+b*b,0n));
 const mass=norm.reduce((a,b)=>a+b),den=8n*100n**BigInt(cost),d=gcd(mass,den);
 const live=norm.map(x=>x>0n),zeros=[1,2,3].filter(k=>!dead&&!live.some((a,b)=>a&&(b&(1<<(3-k)))));
 return {frac:String(mass/d)+(den===d?'':'/'+String(den/d)),dead,zeros,live,cost,emit,transcript};
}
return {code,decode,actions,presets,push,encode,trace,gname}
})();
if(typeof module==='object'&&module.exports)module.exports=Lab;
