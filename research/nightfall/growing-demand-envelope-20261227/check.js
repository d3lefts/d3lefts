'use strict';
// Exact two-candidate evaluation of the proof-size envelope (3.6).
let triples=0,ties=0,distinctTies=0;
for(let v=2;v<=125;v++){
 const B=[1n];for(let a=1;a<=Math.floor(v/2);a++)B.push(B.at(-1)*BigInt(v-a+1)/BigInt(a));
 for(let P=1;P<=v;P++)for(let M=0;M<=Math.floor(v/2);M++){
  const k=Math.floor(M/P),J=Math.ceil(M/P);
  const num=j=>B[Math.min(M,j*P)], den=j=>BigInt(j+1);
  const cmp=(i,j)=>num(i)*den(j)-num(j)*den(i);
  const candidate=cmp(k,J)>=0n?k:J;
  let best=0;for(let j=1;j<=J;j++)if(cmp(j,best)>0n)best=j;
  if(cmp(candidate,best)!==0n)throw Error(JSON.stringify({v,P,M,k,J,best}));
  if(k!==J&&cmp(k,J)===0n)distinctTies++;
  if(k===J)ties++;
  triples++;
 }
}
console.log(JSON.stringify({triples,coincidentCandidates:ties,distinctTies}));
