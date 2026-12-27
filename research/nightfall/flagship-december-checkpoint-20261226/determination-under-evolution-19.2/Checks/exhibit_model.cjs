// Headless arithmetic and event replay using a minimal DOM test double.
const fs = require('fs'), vm = require('vm'), assert = require('node:assert/strict');
const source = fs.readFileSync('Exhibit/NIGHTFALL_Nine_Sites.html','utf8');
const fields = {};
function elem() {
  return {textContent:'',rows:[],dataset:{},value:0,
          setAttribute(k,v){this[k]=v}, add(){},replaceChildren(){this.rows=[]},
          insertRow(){const row={cells:[],insertCell(){const c={};this.cells.push(c);return c}};this.rows.push(row);return row}};
}
for(const m of source.matchAll(/\bid="([^"]+)"/g)){
  assert.ok(!fields[m[1]]);
  fields[m[1]]=elem();
}
for(const id of ['mean','noise'])fields[id].value=source.match(new RegExp('id="'+id+'"[^>]* value="(-?[0-9]+)"'))[1];
fields.layoutNoise.value=90;
const qa={};
for(const key of ['a','e'])qa['[data-'+key+']']=[...source.matchAll(new RegExp('data-'+key+'="([0-9]+)"','g'))].map(m=>{
 const b=elem();b.dataset[key]=m[1];return b});
const document={getElementById:k=>{assert.ok(fields[k],k);return fields[k]},querySelectorAll:k=>qa[k]};
const js=source.match(/<script>([\s\S]*?)<\/script>/)[1];
const {layoutFacts,solvePrice}=vm.runInNewContext(js+"\n;({layoutFacts,solvePrice})",{document,Option:function(){}},{timeout:3000});
assert.equal(fields.value.textContent,'28/45');
qa['[data-a]'][1].onclick();assert.equal(fields.low.textContent,'-25/96');
qa['[data-a]'][0].onclick();assert.equal(fields.middle.textContent,'1/9');
qa['[data-e]'][0].onclick();assert.equal(fields.value.textContent,'0');
const check=(s,p,q)=>{const [n,d=1]=s.split('/').map(Number);assert.equal(n*q,p*d,s)};
for(let i=-48;i<=144;i++){
  fields.mean.value=i;fields.mean.oninput();
  const low=Math.max(-144-9*i,9*i-432),high=432+3*i;
  check(fields.low.textContent,low,864);check(fields.middle.textContent,low+high,1728);check(fields.high.textContent,high,864);
}
for(let j=0;j<=540;j++){
  fields.noise.value=j;fields.noise.oninput();
  const xs=[5400,5400,5400,5400,3600+15*j,3600+15*j,30*j,Math.min(30*j,2880+12*j),Math.min(30*j,1800+15*j),20*j];
  for(let k=0;k<=9;k++){
    const res=fields.rows.rows[k].cells[1].textContent;
    check(res,Math.min(5400,xs[k]),8100);
    fields.sites.value=k;fields.sites.onchange();assert.equal(res,fields.value.textContent);
  }
}
console.log("PASS",process.version,"193 mean records and 5410 error labels. Presets and selectors ran against a DOM test double. Layout is outside this test.");

let freq=[0,0];
for(let mask=0;mask<32768;mask++){
 const expected=Boolean((mask&7)===7||(mask&56)===56);
 let covered=true;
 for(let i=0;i<9;i++){
   const reveals=[6+i,Math.floor(i/3),3+i%3];
   if(!reveals.some(j=>mask&(1<<j)))covered=false
 }
 for(const n of [0,90]){
   const v=layoutFacts(mask,n);
   assert.equal(v.ok,n===0?covered:expected);
   if(v.ok)freq[+(n>0)]++
 }
}
assert.deepEqual(freq,[13009,7680]);
fields.nine.onclick();
for(let j=0;j<=540;j++){
 fields.layoutNoise.value=j;fields.layoutNoise.oninput();
 check(fields.best478.textContent,Math.min(540,360+j),810);
 const failed=j>0&&j<180;
 assert.equal(fields.optimal.textContent,failed?"Strictly less accurate":"Optimal selection");
 if(failed){
   const penalty=fields.reason.textContent.match(/at least ([0-9/]+)\./)[1];
   check(penalty,2*(12960+36*j)+Math.min(4*j,1620-9*j),58320)
 }
}
fields.clean.onclick();fields.empty.onclick();assert.match(fields.reason.textContent,/17\/36\./);
fields.parallel.onclick();fields.moderate.onclick();assert.equal(fields.best478.textContent,'5/9');
fields.none.onclick();assert.equal(fields.tv.textContent,'0');
fields.full.onclick();assert.equal(fields.tv.textContent,'1');
for (const c of ["all","sep","code","both"]){
 fields.state.value=c;
 for(let j=0;j<=540;j++){
  fields.noise.value=j;fields.state.onchange();
  const xs=[5400,5400,5400,5400,3600+15*j,3600+15*j,30*j,Math.min(30*j,2880+12*j),Math.min(30*j,1800+15*j),20*j];
  for(let k=0;k<10;k++)check(fields.rows.rows[k].cells[1].textContent,c==="both"?0:Math.min(5400,xs[k]),8100)
 }
}
console.log("PASS all 32768 layouts at 0 and 1/6, all 541 strip tolerances, and 21640 values across the four state classes.");

let nc=0;
for(const j of [0,1,90,179,180,540])for(let p=1;p<=6;p++)for(let s=0;s<=22;s++)for(let t=0;t<=11;t++){
 const actual=solvePrice(j,p,s,t);
 const q=1+s+2*t;
 let cost=Infinity, count=Infinity, few=Infinity;
 for(let m=0;m<=24;m++){
   let l=j>=180?0:Math.max(0,9*q-3*m);
   if(l>126||(j>0&&l>0))continue;
   const price=m*p+l;
   few=Math.min(few,m+l);
   if(price<cost||(price===cost&&m+l<count)){cost=price;count=m+l}
 }
 if(isFinite(cost))assert.deepEqual([actual.cost,actual.count,actual.few],[cost,count,few]);
 else assert.equal(actual,null);
 nc++;
}
console.log("PASS",nc,"report-price and failure cases against independent capacity bounds");
