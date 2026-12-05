"use strict";
function check(){
  let seed=20261205, maxerr=0, minGap=Infinity, classical=0, quantum=0, nonlinear=0;
  const rng=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed+.5)/4294967296};
  const H=p=>p.reduce((s,x)=>x>0?s-x*Math.log2(x):s,0);
  const eq=(a,b)=>{let e=Math.abs(a-b);maxerr=Math.max(maxerr,e);if(e>1e-8)throw Error(`identity ${a} != ${b}`)};
  const ge=x=>{minGap=Math.min(minGap,x);if(x< -1e-8)throw Error(`negative gap ${x}`)};
  const all=[0,1,2,3], groups=[[0,1],[2],[3]], mask=(x,ss)=>ss.reduce((a,j,k)=>a+(((x>>j)&1)<<k),0);
  const rest=(a,b)=>a.filter(x=>!b.includes(x));
  function marg(p,ss,n=16){let v=Array(1<<ss.length).fill(0);p.forEach((a,x)=>{v[mask(x,ss)]+=a});return v}
  function ent(p,ss){return H(marg(p,ss))}
  function cuts(p,gs){let a=gs.flat();let joint=ent(p,a);return {T:gs.reduce((s,g)=>s+ent(p,g),0)-joint,D:joint-gs.reduce((s,g)=>s+joint-ent(p,rest(a,g)),0)}}
  function norm(p){let s=p.reduce((a,b)=>a+b,0);return p.map(x=>x/s)}
  function cond(p,j,z){return norm(p.map((x,k)=>((k>>j)&1)===z?x:0))}
  function pot(pu,gs){let p=Array(16).fill(0);for(let u=0;u<2;u++)for(let x=0;x<16;x++)p[x]+=pu[u*16+x];let a=gs.flat(),c=cuts(p,gs),up=[pu.slice(0,16).reduce((a,b)=>a+b,0),pu.slice(16).reduce((a,b)=>a+b,0)];let joint=[];for(let u=0;u<2;u++)joint.push(...marg(pu.slice(u*16,u*16+16),a));let J=H(up)+ent(p,a)-H(joint);return {...c,J,R:J-c.D,p}}
  for(let k=0;k<100;k++){
    let pp=Array.from({length:2},()=>groups.map(g=>norm(Array.from({length:1<<g.length},rng)))),w=rng();
    let pu=Array.from({length:32},(_,x)=>{let u=x>>4;return (u?w:1-w)*groups.reduce((s,g,i)=>s*pp[u][i][mask(x,g)],1)});
    let root=pot(pu,groups);ge(root.R);
    for(let j of all){let i=groups.findIndex(g=>g.includes(j)),gs=groups.map(g=>rest(g,[j])),other=rest(all,groups[i]),child=[0,1].map(z=>{let a=pu.map((x,k)=>((k>>j)&1)===z?x:0);let prob=a.reduce((a,b)=>a+b,0);return [prob,pot(norm(a),gs)]});let d=key=>root[key]-child.reduce((s,[w,c])=>s+w*c[key],0);let mi=s=>ent(root.p,[j])+ent(root.p,s)-ent(root.p,[j,...s]);
      let Iu=H([w,1-w])+ent(root.p,[j])-H([0,1].flatMap(u=>marg(pu.slice(u*16,u*16+16),[j])));
      eq(d("J"),Iu);eq(d("D"),mi(other));eq(d("T"),groups.reduce((s,g,k)=>s+(k===i?0:mi(g)),0));eq(d("R"),Iu-mi(other));ge(d("R"));classical++;
    }
  }
  // Complex density matrices are stored as real and imaginary arrays; the
  // real symmetric embedding has each Hermitian eigenvalue twice.
  function reduced(r,ss,read=[],value=0){
    let n=16,d=1<<ss.length,re=Array.from({length:d},()=>Array(d).fill(0)),im=re.map(a=>a.slice()),trace=rest(all,[...ss,...read]);let mass=0;
    for(let x=0;x<n;x++)if(mask(x,read)===value){mass+=r.re[x][x];for(let y=0;y<n;y++)if(mask(y,read)===value&&mask(x,trace)===mask(y,trace)){let a=mask(x,ss),b=mask(y,ss);re[a][b]+=r.re[x][y];im[a][b]+=r.im[x][y]}}
    if(mass>0)for(let i=0;i<d;i++)for(let j=0;j<d;j++){re[i][j]/=mass;im[i][j]/=mass}
    return {re,im,mass};
  }
  function S(r){let d=r.re.length,n=2*d,a=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i<d&&j<d?r.re[i][j]:i>=d&&j>=d?r.re[i-d][j-d]:i<d?-r.im[i][j-d]:r.im[i-d][j]));
    for(let it=0;it<100*n*n;it++){let p=0,q=1,m=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(Math.abs(a[i][j])>m){m=Math.abs(a[i][j]);p=i;q=j}if(m<1e-13)break;
      let t=.5*Math.atan2(2*a[p][q],a[q][q]-a[p][p]),c=Math.cos(t),s=Math.sin(t),pp=a[p][p],qq=a[q][q],pq=a[p][q];for(let j=0;j<n;j++)if(j!==p&&j!==q){let x=a[p][j],y=a[q][j];a[p][j]=a[j][p]=c*x-s*y;a[q][j]=a[j][q]=s*x+c*y}a[p][p]=c*c*pp-2*c*s*pq+s*s*qq;a[q][q]=s*s*pp+2*c*s*pq+c*c*qq;a[p][q]=a[q][p]=0;
    }return H(a.map((v,i)=>Math.max(0,v[i])))/2}
  function chi(r,read,val,observed,quant){
    let base=reduced(r,quant,read,val),s=S(base);for(let z=0;z<(1<<observed.length);z++){let b=reduced(r,quant,[...read,...observed],val+(z<<read.length));if(b.mass>1e-15)s-=b.mass/base.mass*S(b)}return s;
  }
  function qpot(r,gs,read=[],val=0){
    let p=norm(r.re.map((row,x)=>mask(x,read)===val?row[x]:0)),a=gs.flat(),c=cuts(p,gs),B=gs.reduce((s,g)=>s+chi(r,read,val,g,rest(a,g)),0),E=gs.reduce((s,g)=>s+S(reduced(r,g,read,val)),0);return {...c,B,E,Delta:B-c.T-c.D,p}
  }
  for(let k=0;k<24;k++){
    let r={re:Array.from({length:16},()=>Array(16).fill(0)),im:Array.from({length:16},()=>Array(16).fill(0))},rank=k<12?1:3;
    for(let l=0;l<rank;l++){let a=Array.from({length:16},()=>rng()-.5),b=Array.from({length:16},()=>rng()-.5),t=a.reduce((s,x,i)=>s+x*x+b[i]*b[i],0)*rank;for(let x=0;x<16;x++)for(let y=0;y<16;y++){r.re[x][y]+=(a[x]*a[y]+b[x]*b[y])/t;r.im[x][y]+=(b[x]*a[y]-a[x]*b[y])/t}}
    let root=qpot(r,groups);ge(root.Delta);if(rank===1)eq(root.B,root.E);
    for(let j of all){let gs=groups.map(g=>rest(g,[j])),pr=marg(root.p,[j]),child=[0,1].map(z=>qpot(r,gs,[j],z));let d=key=>root[key]-pr.reduce((s,w,z)=>s+w*child[z][key],0);ge(d("Delta"));eq(d("B"),d("T")+d("D")+d("Delta"));if(rank===1){let i=groups.findIndex(g=>g.includes(j));eq(d("E"),chi(r,[],0,[j],rest(all,groups[i]))+groups.reduce((s,g,k)=>s+(k===i?0:chi(r,[],0,[j],g)),0))}quantum++;
    }
  }
  // Weighted ternary Latin-square support: exact disjointness on each cut.
  const words=Array.from({length:9},(_,x)=>[Math.floor(x/3),x%3,(Math.floor(x/3)+x%3)%3]);
  for(let k=0;k<32;k++){let p=norm(words.map(rng));for(let i=0;i<3;i++){let seen=new Set();for(let x of words){let key=x.filter((_,j)=>j!==i).join(",");if(seen.has(key))throw Error("support collision");seen.add(key)}}let e=0;for(let i=0;i<3;i++){let m=[0,0,0];words.forEach((x,j)=>m[x[i]]+=p[j]);e+=H(m)}let D=H(p),T=e-D;eq(D+T,e);nonlinear++}
  return {seed:20261205,classicalReads:classical,quantumReads:quantum,weightedTernaryControls:nonlinear,maxIdentityResidual:maxerr,minTestedGap:minGap,tolerance:1e-8};
}
console.log(JSON.stringify(check(), null, 2));
