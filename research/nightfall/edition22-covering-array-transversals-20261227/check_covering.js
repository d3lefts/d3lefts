// Independent finite checks for the Edition 22 tier-j box transversal.
// Run: node check_covering.js (no dependencies).
function check() {
  function assert(x,m){if(!x)throw Error(m)}
  const perm=a=>a.length===0?[[]]:a.flatMap((v,i)=>a.indexOf(v)===i?perm(a.filter((_,j)=>j!==i)).map(w=>[v,...w]):[]);
  const choose=(n,r,s=0)=>r===0?[[]]:Array.from({length:n-s-r+1},(_,i)=>i+s).flatMap(i=>choose(n,r-1,i+1).map(t=>[i,...t]));
  const words=n=>n===0?[[]]:words(n-1).flatMap(w=>[0,1,2].map(x=>[...w,x]));
  let cols=[];
  for(const a of perm([0,0,1,2]).concat(perm([0,1,1,2]),perm([0,1,2,2])))
    for(const b of perm([0,1,2]))cols.push(a.concat([0,1,2],b));
  const adj=cols.map((u,i)=>new Set(cols.map((v,j)=>j>i&&new Set(u.map((x,k)=>3*x+v[k])).size===9?j:-1).filter(x=>x>=0)));
  let edges=0,triangles=0,k4=0;
  for(let i=0;i<cols.length;i++)for(const j of adj[i]){edges++;for(const k of adj[j])if(adj[i].has(k)){triangles++;for(const l of adj[k])if(adj[i].has(l)&&adj[j].has(l))k4++}}
  assert(cols.length===216&&edges===1296&&triangles===1224&&k4===0,"ten-row impossibility");
  // Cyclic shifts and sign-negated shifts of 01112, together with zero.
  let A=[[0,0,0,0,0]], w=[0,1,1,1,2];
  for(let s=0;s<5;s++){let a=w.map((_,i)=>w[(i+s)%5]);A.push(a,a.map(x=>x===0?0:3-x))}
  let projections=0;
  for(const J of choose(5,2)){assert(new Set(A.map(a=>J.map(i=>a[i]).join(""))).size===9,"strength 2");projections++}
  // Every possible tier-2 box is fixed both indices in J, and fixes
  // either the x or y index at every other grid. Verify each orientation.
  let boxes=0,totalIncidences=0,minHits=Infinity,maxHits=0;
  for(const J of choose(5,2))for(let mask=0;mask<8;mask++){
    const hit=new Map();
    for(const x of words(5))for(const a of A){
      const y=x.map((v,i)=>(v+a[i])%3);
      let key="",b=0;
      for(let i=0;i<5;i++)key+=J.includes(i)?String(x[i])+String(y[i]):String((mask>>b++&1)?y[i]:x[i]);
      hit.set(key,(hit.get(key)||0)+1);
    }
    assert(hit.size===3**7,"tier-2 box missed");
    boxes+=hit.size;for(const v of hit.values()){totalIncidences+=v;minHits=Math.min(minHits,v);maxHits=Math.max(maxHits,v)}
  }
  assert(boxes===174960&&totalIncidences===213840&&minHits===1&&maxHits===2,"box tally");
  const OA=words(2).map(([a,b])=>[a,b,(a+b)%3,(a+2*b)%3]);
  for(const J of choose(4,2))assert(new Set(OA.map(a=>J.map(i=>a[i]).join(""))).size===9,"OA(9,4,3,2)");
  return {vertices:cols.length,edges,triangles,four_cliques:k4,covering_array:A,verified_strength_two_projections:projections,transversal_size:3**5*A.length,tier_two_boxes:boxes,incidences:totalIncidences,minHits,maxHits,OA_projections:6};
}
console.log(JSON.stringify(check(),null,2));
