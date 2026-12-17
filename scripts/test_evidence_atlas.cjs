"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const dir=path.join(__dirname,"..","docs");
const N=require(path.join(dir,"evidence-atlas-core.js"));
const seed=JSON.parse(fs.readFileSync(path.join(dir,"evidence-atlas-data.json"),"utf8"));
assert.equal(seed.schema,"nightfall.evidence-atlas.v1");
assert.equal(new Set(seed.results.map(x=>x.id)).size,seed.results.length);
assert(seed.reviews.some(x=>x.id==="C-10"&&x.limit.includes("Not Lean")));
assert.equal(seed.publishing.reviewedCairnClaims.length,15);
assert.equal(N.evidenceUrl("javascript:alert(1)"),"");
assert.equal(N.blob("research/../not.lean","1".repeat(40),2),"");
function entry(blob, id, run, extra={}){
  return {blob:blob.repeat(40),declaration:id,path:"research/NF/Main.lean",head:"1".repeat(40),run,job:123,line:4,...extra};
}
const scan={utc:"2026-12-17T00:00:00Z",budget_exhausted:true};
const got=N.summarize({schema:"nightfall.proof-receipt-index.v1",records:[
  entry("2","Nightfall.same",40),entry("2","Nightfall.same",43),entry("3","Nightfall.same",44),
  entry("3","Nightfall.new",45),entry("3","Nightfall.invalid",46,{path:"research/../bad.lean"})
],last_scan:scan,unresolved:[{}]});
assert.equal(got.count,4);assert.equal(got.unique,3);assert.equal(got.invalid,1);assert.equal(got.unresolved,1);
assert.deepEqual(got.rows.map(x=>x.run),[45,44,43]);assert.equal(got.scan.budget_exhausted,true);
assert.equal(N.receiptRow(got.rows[0]).review,"Not inferred");
assert.equal(N.receiptRow(got.rows[0]).source,"https://github.com/d3lefts/d3lefts/blob/"+"1".repeat(40)+"/research/NF/Main.lean#L4");
const results=N.researchRows(seed.results,[{id:"q2-c105",title:"Alias update",tier:"merged-lean",source:"https://example.com/revision"},
 {id:"new-claim",title:"New research",claim:"new",tier:"analytic"}],[{id:"NF-NEW",title:"New catalogue",validity:"analytic",review:"none-recorded"}]);
assert.equal(results.length,seed.results.length+2);
assert.equal(results.find(x=>x.id==="Q2-FINITE").log,"https://example.com/revision");
assert.equal(results.find(x=>x.id==="Q2-FINITE").review,seed.results.find(x=>x.id==="Q2-FINITE").review);
assert.equal(results.find(x=>x.id==="REC-new-claim").review,"Not stated");
assert(N.csv([{title:"=1+1",claim:'has "quotes"'}]).includes("\"'=1+1\",\"has \"\"quotes\"\"\""));
for(const f of ["index.html","publications.html","proof-receipts.html","recent-research.html"]){
 assert(fs.readFileSync(path.join(dir,f),"utf8").includes('href="evidence-atlas.html"'));
}
console.log("PASS: fresh claim ingestion, receipt deduplication, proof-scope separation, safe export, four discovery links");
