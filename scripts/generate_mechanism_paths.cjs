"use strict";
// Read-only editorial projections of the existing registries. No copied proof
// status, inferred mathematical edges, or mutations of the source inventories.
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const root=path.resolve(__dirname,".."), docs=path.join(root,"docs");
require(path.join(docs,"research-registry.js"));
const R=global.NightfallRegistry, T=require(path.join(docs,"theory-map-data.js"));
const X=require(path.join(docs,"theory-evidence-links.json"));
const esc=x=>String(x??"").replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const link=(url,label)=>'<a href="'+esc(url)+'">'+esc(label)+'</a>';
const types={"finite-check":"Exact finite check",method:"Documented method","open-premise":"Open premise",analogy:"Analogy only",context:"Prior context",comparison:"Model comparison",open:"Unproved bridge",note:"Research note"};
const statuses={published:"Published antecedent",kernel:"Scoped kernel evidence",finite:"Exact finite instance",analytic:"Analytic / unrefereed",conditional:"Conditional",open:"Unresolved",method:"Documented method"};
const theory=id=>T.nodes.find(n=>n.id===id);
const edgeKey=e=>e.from+"/"+e.to;
// These are navigation groupings of existing typed edges, not new edges.
// Explicit edge identity prevents a future graph edit from silently changing a path.
const routes=[
 ["finite-limit","Finite-to-infinite bridges","Follow the original-source projection, finite inequality and unresolved limit step.",["aa/q2-finite","q2-finite/q2-l2","q2-l2/q2-infinite","q2-infinite/closure"]],
 ["information-models","Information and observation","Compare exact recovery, prediction and oracle contracts without identifying inequivalent models.",["degree/palette","palette/spectral","spectral/oracles","palette/q2-finite","oracles/physical"]],
 ["construction-obstruction","Construction and obstruction","Separate feasible witnesses from the missing matching lower bound or global certificate.",["sidon/sidon30","sidon30/optimum","overlap/optimum"]],
 ["quantum-transfer","Quantum model transfer","Identify which geometry and continuation relations are documented and which physical bridge remains open.",["sld0/sld","sld/werner","werner/physical","sld/receipts"]],
 ["certificate-composition","Certificate composition","Follow named receipt scope through the passport to the missing terminal theorem.",["mathlib/receipts","receipts/passport","passport/closure","q2-l2/receipts"]],
 ["permission-transfer","Authority and evidence","Keep model comparison, source dependencies and effect-time enforcement separate.",["camel/asua","asua/permission","permission/effect","permission/passport"]],
 ["external-architecture","External proof architecture","Read the external Hodge methods as a source-bound architecture, not a NIGHTFALL proof or a new transfer theorem.",["hodge-four-plus-two/hodge-norm-contact","hodge-norm-contact/hodge-cech-derham","hodge-cech-derham/hodge-pcurvature","hodge-pcurvature/hodge-specialization","hodge-specialization/closure"]]
];
const noteBase="research/nightfall/structural_information/";
const notes=[
 {id:"rigidity-certificate",title:"Rigidity to certificate",scope:"A finite independent-mode decomposition reduces cancellation to rational coefficient tests. Injectivity alone does not ensure robust separation.",limit:"The dated note distinguishes first-strip continuation from higher-layer formal channels beyond the natural boundary; synthetic tests do not enumerate actual zeta-zero fibers. No Lean, external review or priority clearance asserted.",source:noteBase+"RIGIDITY_TO_CERTIFICATE_PRINCIPLE_20261122.md",checker:"scripts/rigidity_to_certificate_exact_audit.py",next:"Challenge the complete mode decomposition and probe conditioning before transferring the principle."},
 {id:"tensor-tail",title:"Full-rank tensor tail rigidity",scope:"A full-rank tail forces reference-row agreement outside active circuit sites in the documented product-tensor argument.",limit:"Author-side proof conditional on the stated Lovitz / Lovitz–Petrov support theorem; finite checker does not establish an end-to-end Lean theorem or a quantum simulator. External referee and priority review remain open.",source:noteBase+"TENSOR_ALL_LOCAL_DIMENSIONS_RANK_RIGIDITY_20261122.md",checker:noteBase+"check_tensor_allq_tail_rigidity.py",next:"Audit the imported circuit-support theorem and the exact-site argument independently."}
];
function audit(){
 const all=T.edges.map(edgeKey), mapped=routes.flatMap(r=>r[3]);
 assert.equal(new Set(all).size,all.length,"Theory edge keys must be unique");
 assert.deepEqual([...mapped].sort(),[...all].sort(),"Every theory edge must be indexed exactly once; reconcile changes explicitly");
 for(const e of R.edges){assert.ok(R.claimById(e.from)&&R.mechanismById(e.to)&&e.source&&types[e.relation]);}
 for(const e of T.edges){assert.ok(theory(e.from)&&theory(e.to)&&types[e.kind]&&e.note);}
 for(const n of notes)for(const p of [n.source,n.checker])assert.ok(fs.existsSync(path.join(root,p)),p);
}
function tag(type){return '<span class="mp-tag" data-kind="'+esc(type)+'">'+esc(types[type])+'</span>';}
function passport(c){
 return '<details class="mp-passport" id="path-passport-'+esc(c.id)+'"><summary><strong>'+esc(c.title)+'</strong><span>'+esc(c.validity.label)+'</span></summary><div class="mp-detail"><p>'+esc(c.statement)+'</p><dl><div><dt>Conditions</dt><dd>'+esc(c.conditions)+'</dd></div>'+R.dimensions.map(d=>'<div><dt>'+esc(d)+'</dt><dd><strong>'+esc(c[d].label)+'</strong> — '+esc(c[d].detail)+'</dd></div>').join("")+'</dl><h4>Open obligations</h4><ul>'+c.open.map(s=>'<li>'+esc(s)+'</li>').join("")+'</ul><h4>Sources and checkers</h4><ul>'+c.sources.map(s=>'<li>'+link(s.url,s.label)+'</li>').join("")+'</ul><p>'+link("passport.html?claim="+c.id,"Original Proof Passport")+' · '+link("discovery-journal.html","Discovery journal")+'</p></div></details>';
}
function historicEdge(e){
 const c=R.claimById(e.from);
 return '<article class="mp-edge" data-path-edge data-relation="'+esc(e.relation)+'">'+tag(e.relation)+'<h4>'+esc(c.title)+'</h4><p><strong>'+esc(e.label)+'</strong> — '+esc(e.note)+'</p><p class="mp-meta">'+esc(c.validity.label)+'</p><div class="mp-links">'+link(e.source,"Relationship source")+link("passport.html?claim="+c.id,"Proof Passport")+link("#path-passport-"+c.id,"Inspect evidence dimensions")+'</div></article>';
}
function theoryEdge(e){
 const a=theory(e.from), b=theory(e.to);
 return '<article class="mp-edge" data-path-edge data-relation="'+esc(e.kind)+'">'+tag(e.kind)+'<h4>'+esc(a.title)+' <span aria-label="to">→</span> '+esc(b.title)+'</h4><p>'+esc(e.note)+'</p><div class="mp-endpoints">'+[a,b].map(n=>{
  const x=X.bindings[n.id];return '<div><p class="mp-meta">'+esc(statuses[n.status])+'</p><strong>'+esc(n.title)+'</strong><p>'+esc(n.limit)+'</p><p class="mp-meta">Next check: '+esc(n.next)+'</p><div class="mp-links">'+link(n.source,n.sourceLabel)+link("theory.html?node="+n.id+"#theory-inspector",x?"Scope, mapped passports & receipts":"Scope & primary evidence")+'</div></div>';
 }).join("")+'</div></article>';
}
function card(id,title,desc,group,edges){
 return '<details class="mp-card" id="path-'+esc(id)+'" data-path-card><summary><span class="mp-meta">'+esc(group)+' · '+edges.length+' relationship'+(edges.length===1?"":"s")+'</span><strong>'+esc(title)+'</strong><span>'+esc(desc)+'</span></summary><div class="mp-body">'+edges.join("")+'</div></details>';
}
function render(){
 audit();
 const historic=R.mechanisms.map(m=>card(m.id,m.title,m.description+" "+m.scope,"Historical registry",R.edges.filter(e=>e.to===m.id).map(historicEdge)));
 const current=routes.map(([id,title,desc,keys])=>card(id,title,desc,"Theory Atlas",keys.map(k=>theoryEdge(T.edges.find(e=>edgeKey(e)===k)))));
 const sources=notes.map(n=>'<details class="mp-card" id="path-'+esc(n.id)+'" data-path-card><summary><span class="mp-meta">Dated research note · 2026-11-22</span><strong>'+esc(n.title)+'</strong><span>'+esc(n.scope)+'</span></summary><div class="mp-body"><article class="mp-edge" data-path-edge data-relation="note">'+tag("note")+'<p>'+esc(n.limit)+'</p><p><strong>Next check:</strong> '+esc(n.next)+'</p><div class="mp-links">'+link("https://github.com/d3lefts/d3lefts/blob/main/"+n.source,"Source note")+link("https://github.com/d3lefts/d3lefts/blob/main/"+n.checker,"Finite checker")+'</div></article></div></details>');
 return `<section class="mp-section" id="pathways" aria-labelledby="mp-title">
<div class="mp-heading"><div><p class="mp-meta">RESEARCH PATHWAYS</p><h2 id="mp-title">Follow a <em>mechanism.</em></h2><p>Explore the mechanism, the mathematical scope, the evidence and the next unresolved step. Start with a documented method or an open bridge; follow its source rather than inferring a theorem from its neighbours.</p></div><aside><strong>${R.mechanisms.length+routes.length+notes.length} pathways &amp; mechanism records</strong><p>${R.edges.length} historical links · ${T.edges.length} Theory Atlas links · ${notes.length} sourced notes. These are editorial projections of dated registries, not counts of discoveries or certified transfers.</p></aside></div>
<div class="mp-jumps"><a href="#mechanism-library">Method library</a><a href="#transfer-map">Transfer map</a><a href="#research-notes">Research notes</a><a href="#path-passports">Discovery passports</a><a href="#atlas-explore">Original graph</a></div>
<div class="mp-controls" id="mp-controls" hidden><div><label for="mp-search">Find a mechanism or discovery</label><input id="mp-search" type="search" placeholder="e.g. rigidity, overlap, certificate"></div><div><label for="mp-relation">Relationship type</label><select id="mp-relation"><option value="all">All relationships</option>${Object.entries(types).map(([k,v])=>'<option value="'+k+'">'+esc(v)+'</option>').join("")}</select></div><button id="mp-reset" type="button">Reset</button><p role="status" id="mp-count"></p></div>
<div class="mp-group" id="mechanism-library"><h3>Reusable mechanisms</h3><p>Five original Constellation categories. The edge type, not the category title, defines the level of support.</p><div class="mp-grid">${historic.join("")}</div></div>
<div class="mp-group" id="transfer-map"><h3>Research transfer map</h3><p>Seven navigable groupings of the existing Theory Atlas connections. Open bridges and model comparisons are kept separate from documented methods.</p><div class="mp-grid">${current.join("")}</div></div>
<div class="mp-group" id="research-notes"><h3>Mechanisms from the research archive</h3><p>Two dated source notes, indexed separately from the graph. No new mathematical edge or proof status is asserted.</p><div class="mp-grid">${sources.join("")}</div></div>
<div class="mp-group" id="path-passports"><h3>Discovery passports</h3><p>Original historical claims rendered from their canonical passports: validity, reproducibility, originality and significance remain independent. Active and source-specific Lean evidence are available via the existing Theory Atlas inspectors.</p><div class="mp-passports">${R.claims.map(passport).join("")}</div><p>${link("active-proof-passport.html","Active Proof Passports")} · ${link("evidence-atlas.html","Full Evidence Atlas")} · ${link("review.html","Independent review")}</p></div>
</section>`;
}
function journalEvents(){
 return R.events.map(e=>({date:e.date,kind:e.kind||"archived event",title:e.claimTitle+": "+e.label,detail:e.detail,url:e.url,claimId:e.claimId}));
}
if(require.main===module){
 if(process.argv.includes("--journal-events")){audit();process.stdout.write(JSON.stringify(journalEvents()));}
 else {
  const file=path.join(docs,"atlas.html"), old=fs.readFileSync(file,"utf8"), start="<!-- BEGIN GENERATED PATHWAYS -->", end="<!-- END GENERATED PATHWAYS -->";
  assert.ok(old.includes(start)&&old.includes(end),"Missing pathway insertion markers");
  const next=old.slice(0,old.indexOf(start)+start.length)+"\n"+render()+"\n"+old.slice(old.indexOf(end));
  if(process.argv.includes("--check"))assert.equal(old,next,"Mechanism pathways are stale; regenerate");
  else fs.writeFileSync(file,next);
  console.log("Mechanism pathways: "+R.mechanisms.length+" historical categories, "+routes.length+" Theory Atlas pathways, "+notes.length+" source notes, "+R.claims.length+" passports.");
 }
}
module.exports={render,audit,journalEvents,routes,notes};
