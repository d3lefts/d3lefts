"use strict";
const test=require("node:test"), assert=require("node:assert/strict"), fs=require("node:fs");
const {render,audit,journalEvents,routes,notes}=require("../scripts/generate_mechanism_paths.cjs");
require("../docs/research-registry.js");
const R=global.NightfallRegistry,T=require("../docs/theory-map-data.js"), X=require("../docs/theory-evidence-links.json");
const html=render();
test("source projections are exhaustive and no new edges are inferred",()=>{
 audit();
 assert.equal(routes.flatMap(r=>r[3]).length,T.edges.length);
 assert.equal((html.match(/data-path-edge/g)||[]).length,R.edges.length+T.edges.length+notes.length);
 assert.equal((html.match(/data-path-card/g)||[]).length,R.mechanisms.length+routes.length+notes.length);
 for(const e of [...R.edges,...T.edges]){
  assert.ok(html.includes('data-relation="'+(e.relation||e.kind)+'"'));
 }
 assert.match(html,/not counts of discoveries or certified transfers/);
});
test("canonical evidence crosswalk remains the destination, not an inferred certificate",()=>{
 for(const [id] of Object.entries(X.bindings)){
  if(T.edges.some(e=>e.from===id||e.to===id))assert.ok(html.includes("theory.html?node="+id+"#theory-inspector"));
 }
 assert.match(html,/Unproved bridge/);assert.match(html,/Analogy only/);assert.match(html,/Conditional/);
 assert.ok(html.includes("No new mathematical edge or proof status is asserted"));
});
test("all historical passports expose independent dimensions and primary sources",()=>{
 for(const c of R.claims){
  assert.ok(html.includes('id="path-passport-'+c.id+'"'));
  assert.ok(html.includes("passport.html?claim="+c.id));
  for(const d of R.dimensions)assert.ok(html.includes("<dt>"+d+"</dt>"));
  for(const s of c.sources)assert.ok(html.includes(s.url.replace(/&/g,"&amp;")));
 }
});
test("journal preserves correction and failure event sources without promotion",()=>{
 const events=journalEvents(), journal=fs.readFileSync("docs/discovery-journal.html","utf8");
 assert.equal(events.length,R.events.length);
 assert.ok(events.some(e=>e.kind==="negative-result"));
 assert.ok(events.some(e=>e.kind==="scope-correction"));
 for(const e of events){
  assert.ok(journal.includes("passport.html?claim="+e.claimId));
  assert.ok(journal.includes(e.url.replace(/&/g,"&amp;")));
 }
});
