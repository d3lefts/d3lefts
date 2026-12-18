import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {createServer} from "node:http";
import {readFile} from "node:fs/promises";
import {join,normalize,resolve,sep} from "node:path";
import {chromium} from "playwright-core";

const root=resolve("docs");
const pages=["index.html","living-paper.html","erdos-paper.html","join.html","constellation.html","review.html","evidence.html","agenda.html","research.html","exact-research.html","desk.html","frontier.html","portfolio.html","product-space-influence.html","theory.html","optimization-frontier.html","discovery-journal.html","atlas.html"];
const types={".html":"text/html; charset=utf-8",".css":"text/css; charset=utf-8",".js":"text/javascript; charset=utf-8",".svg":"image/svg+xml"};
const server=createServer(async (req,res)=>{
 try{
  const pathname=decodeURIComponent(new URL(req.url,"http://localhost").pathname);
  const file=resolve(join(root,normalize(pathname).replace(/^\/+/,"")||"index.html"));
  if(file!==root&&!file.startsWith(root+sep)){res.writeHead(403).end();return;}
  const data=await readFile(file);
  const ext=file.slice(file.lastIndexOf("."));
  res.writeHead(200,{"Content-Type":types[ext]||"application/octet-stream"}).end(data);
 }catch{res.writeHead(404).end("Missing");}
});
await new Promise(resolve=>server.listen(0,"127.0.0.1",resolve));
const port=server.address().port;
const origin="http://127.0.0.1:"+port+"/";
let browser;
try{
 const executablePath=process.env.CHROME_BIN||"/usr/bin/chromium";
 browser=await chromium.launch({headless:true,executablePath,args:["--no-sandbox"]});
 for(const width of [390,768,1024,1280,1440]){
  const page=await browser.newPage({viewport:{width,height:850}});
  const faults=[];
  page.on("pageerror",e=>faults.push(e.message));
  page.on("response",r=>{if(r.url().startsWith(origin)&&r.status()>=400)faults.push(r.url()+" "+r.status());});
  for(const file of pages){
   await page.goto(origin+file,{waitUntil:"load"});
   const menu=page.locator("#menu-button");
   const nav=page.locator("#site-nav");
   assert.equal(await menu.count(),1,file+" missing menu");
   assert.equal(await nav.count(),1,file+" missing nav");
   // The published site stylesheet uses the collapsed nav through 1300px.
   const mobile=width<=1300;
   assert.equal(await menu.isVisible(),mobile,file+" menu visibility at "+width);
   assert.equal(await nav.isVisible(),!mobile,file+" nav visibility at "+width);
   if(mobile){
    await menu.click();
    assert.equal(await menu.getAttribute("aria-expanded"),"true",file+" expand state");
    assert.equal(await nav.isVisible(),true,file+" menu opens");
    const links=nav.locator("a");
    for(let j=0;j<await links.count();j++)
     assert.equal(await links.nth(j).isVisible(),true,file+" hidden menu link "+j);
    await page.keyboard.press("Escape");
    assert.equal(await nav.isVisible(),false,file+" Escape closes menu");
    assert.equal(await menu.getAttribute("aria-expanded"),"false",file+" Escape state");
   }
   if(file==="theory.html"){
    const nodes=page.locator(".theory-node");
    assert.equal(await nodes.count(),29,"Theory atlas retains all original and extension nodes");
    const boxes=await nodes.evaluateAll(els=>els.map(e=>{const r=e.getBoundingClientRect();return {id:e.dataset.node,x:r.x,y:r.y,w:r.width,h:r.height}}));
    for(let i=0;i<boxes.length;i++)for(let j=i+1;j<boxes.length;j++){
     const a=boxes[i],b=boxes[j];
     assert.ok(!(a.x<b.x+b.w-1&&b.x<a.x+a.w-1&&a.y<b.y+b.h-1&&b.y<a.y+a.h-1),a.id+" overlaps "+b.id+" at "+width);
    }
   }
   if(file==="optimization-frontier.html"||file==="discovery-journal.html"){
    const count=page.locator("#dv-count"), q=page.locator("#dv-search");
    const n=await page.locator("[data-discovery-item]").count();
    assert.ok(n>0,file+" static entries");
    assert.equal(await count.innerText(),n+" of "+n+" entries");
    await q.fill("definitely-no-matching-discovery-xyz");
    assert.equal(await count.innerText(),"0 of "+n+" entries");
    await page.getByRole("button",{name:"Clear",exact:true}).click();
    assert.equal(await count.innerText(),n+" of "+n+" entries");
    assert.equal(await page.locator("[data-discovery-item]:visible").count(),n);
    assert.equal(await page.locator(".nf-journey-rail,.nf-process-thread").count(),0,"No redundant navigation on discovery views");
   }
   if(file==="atlas.html"){
    const cards=page.locator("[data-path-card]"), total=await cards.count();
    assert.equal(total,14,"Five historic mechanisms, seven theory pathways, two source notes");
    assert.equal(await page.locator(".mp-passport").count(),11);
    await page.locator("#mp-search").fill("rigidity");
    assert.ok(await page.locator("[data-path-card]:visible").count()>0);
    await page.locator("#mp-relation").selectOption("note");
    assert.equal(await page.locator("[data-path-card]:visible").count(),2);
    await page.locator("#mp-search").fill("no-such-mathematical-pathway-xyz");
    assert.equal(await page.locator("[data-path-card]:visible").count(),0);
    await page.locator("#mp-reset").click();
    assert.equal(await page.locator("[data-path-card]:visible").count(),total);
    await page.locator("#path-finite-limit summary").click();
    assert.equal(await page.locator("#path-finite-limit").getAttribute("open"),"");
    assert.ok(await page.locator("#path-finite-limit a[href='theory.html?node=q2-l2#theory-inspector']").first().isVisible());
    await page.locator("#path-finite-limit summary").click();
   }
   const overflow=await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth);
   if(overflow>3){
    const culprits=await page.evaluate(()=>[...document.body.querySelectorAll("*")].map(el=>({el,rect:el.getBoundingClientRect()})).filter(x=>x.rect.right>innerWidth+3&&x.rect.width>0).slice(0,8).map(x=>({tag:x.el.tagName,class:x.el.className?.baseVal??x.el.className,scrollWidth:x.el.scrollWidth,right:Math.round(x.rect.right)})));
    assert.fail(file+" horizontal overflow "+overflow+"px at "+width+"; culprits="+JSON.stringify(culprits));
   }
  }
  if(width===390||width===1440){
   const ctx=page.context();
   const headers={"access-control-allow-origin":"*"};
   let version=0;
   const entry=(i)=>({run:800010+i,job:900001,declaration:"Nightfall.AtlasFixture.endpoint"+i,blob:String(2+i).repeat(40),head:"1".repeat(40),path:"research/nightfall/Fixture.lean",line:4,kind:"observed-named-ci-report",axioms:[]});
   const chunkBody=JSON.stringify([entry(0),entry(1)]);
   const digest=createHash("sha256").update(chunkBody).digest("hex");
   const chunkPath="proof-receipt-batches/records-"+digest+".json";
   const routes=[
    ["https://raw.githubusercontent.com/**/"+chunkPath,r=>r.fulfill({headers,contentType:"application/json",body:chunkBody})],
    ["**/git/ref/heads/proof-receipt-data",r=>r.fulfill({headers,json:{object:{sha:String(2+version).repeat(40)}}})],
    ["https://raw.githubusercontent.com/**/proof-receipts-manifest.json",r=>r.fulfill({headers,json:{schema:"nightfall.proof-receipt-shards.v1",summary:{count:version?2:1,unique:version?2:1,unresolved:0,rows:version?[entry(0),entry(1)]:[entry(0)]},shards:{records:[{path:chunkPath,sha256:digest,count:2,bytes:Buffer.byteLength(chunkBody)}],unresolved:[]},last_scan:{utc:"2026-12-18T01:00:00Z",budget_exhausted:true}}})],
    ["https://raw.githubusercontent.com/**/proof-receipts-live.json",r=>r.fulfill({headers,json:{schema:"nightfall.proof-receipt-index.v1",records:version?[entry(0),entry(1)]:[entry(0),entry(0)],last_scan:{utc:"2026-12-18T01:00:00Z",budget_exhausted:true},unresolved:[{}]}})],
    ["https://raw.githubusercontent.com/**/CLAIMS.json",r=>r.fulfill({headers,json:{schema_version:"1.0",claims:[{id:"NF-ATLAS-LIVE",title:"New catalogue claim",validity:"analytic"}]}})],
    ["**/recent-research.json",r=>r.fulfill({headers,json:{schema:"nightfall.recent-research-passports.v1",claims:[{id:"journal-"+version,title:"Live journal discovery "+version,tier:"analytic"}]}})]
   ];
   for(const [url,handler] of routes)await ctx.route(url,handler);
   await page.goto(origin+"evidence-atlas.html",{waitUntil:"load"});
   await page.getByText("Published Lean receipt feed",{exact:false}).waitFor();
   assert.equal(await page.locator("#ea-endpoint-total").innerText(),"1");
   await page.locator("#ea-search").fill("New catalogue claim");
   await page.getByRole("heading",{name:"New catalogue claim"}).waitFor();
   version=1;
   await page.getByRole("button",{name:"Check for updates"}).click();
   await page.locator("#ea-search").fill("Live journal discovery 1");
   await page.getByRole("heading",{name:"Live journal discovery 1"}).waitFor();
   await page.getByRole("button",{name:"Recent Lean receipts"}).click();
   await page.locator("#ea-search").fill("endpoint1");
   await page.getByRole("heading",{name:"Nightfall.AtlasFixture.endpoint1"}).waitFor();
   assert.equal(await page.locator("#ea-endpoint-total").innerText(),"2");
   await page.getByRole("button",{name:"Outside reviews"}).click();
   await page.locator("#ea-search").fill("C-74");
   await page.getByRole("heading",{name:"Sidon · all 28 progression constraints essential"}).waitFor();
   const [csv]=await Promise.all([page.waitForEvent("download"),page.getByRole("button",{name:"Export filtered CSV"}).click()]);
   assert.equal(csv.suggestedFilename(),"nightfall-evidence-reviews.csv");
   assert.ok((await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth))<=3,"Evidence Atlas fits "+width+"px");
   await page.goto(origin+"proof-receipts.html",{waitUntil:"load"});
   await page.getByText("Showing recent named receipts.",{exact:false}).waitFor();
   await page.getByRole("button",{name:"Load full receipt index"}).click();
   await page.getByText("Full published index loaded.",{exact:false}).waitFor();
   await page.locator("#receipt-search").fill("endpoint1");
   await page.getByRole("heading",{name:"Nightfall.AtlasFixture.endpoint1"}).waitFor();
   for(const [url,handler] of routes)await ctx.unroute(url,handler);
  }
  // The Theory Atlas is a real browser integration, not merely a JSON join.
  await page.goto(origin+"theory.html",{waitUntil:"load"});
  await page.locator('#theory-registry-status[data-complete="true"]').waitFor({timeout:10000});
  assert.match(await page.locator("#theory-registry-status").innerText(),/4\/4/,
    "All four canonical proof/custody registries load on the atlas");
  await page.locator('[data-node="q2-finite"]').click();
  assert.equal(await page.locator("#theory-evidence-detail .theory-evidence-certificate").count(),2,
    "Finite native C105 has only its two actual-source Lean certificates");
  assert.match(await page.locator("#theory-evidence-detail").innerText(),/InfinitePiQ2NativeSupportedTerminal/,
    "The concrete native supported declaration is visible");
  assert.doesNotMatch(await page.locator("#theory-evidence-detail").innerText(),/q2-finite-current/,
    "Historical common-alphabet overlay is not substituted as native certificate");
  await page.locator('[data-node="q2-infinite"]').click();
  assert.match(await page.locator("#theory-evidence-detail").innerText(),/CONDITIONAL SOURCE RECEIPT/,
    "Infinite theorem is identified as a conditional limit");
  assert.match(await page.locator("#theory-evidence-detail").innerText(),/UNPROVED GRAPH BRIDGE/,
    "Open mathematical arrows remain visible next to kernel receipts");
  await page.locator('#theory-register-tabs [data-collection="active"]').click();
  assert.equal(await page.locator("#theory-register-results .theory-catalog-item").count(),15,
    "All active proof passports appear in the public evidence library");
  await page.locator('#theory-register-tabs [data-collection="historical"]').click();
  assert.equal(await page.locator("#theory-register-results .theory-catalog-item").count(),11,
    "All historical frozen proof passports appear without promotion");
  await page.locator('#theory-register-tabs [data-collection="overlay"]').click();
  assert.equal(await page.locator("#theory-register-results .theory-catalog-item").count(),4,
    "All four original Lean overlay records remain discoverable");
  await page.locator('#theory-register-tabs [data-collection="provenance"]').click();
  assert.equal(await page.locator("#theory-register-results .theory-catalog-item").count(),67,
    "All historical Lean modules remain linked to source custody, not invented global proofs");
  await page.locator("#theory-register-search").fill("ActualPosteriorInfluence");
  assert.equal(await page.locator("#theory-register-results .theory-catalog-item").count(),1,
    "Source custody search is precise and reproducible");
  await page.locator("#theory-register-search").fill("");
  assert.ok((await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth))<=3,
    "Theory Atlas registry UI must fit at "+width+"px");
  if(width===390){
   // An unlisted page must still render its real canonical records.
   await page.goto(origin+"portfolio.html",{waitUntil:"load"});
   assert.equal(await page.locator("#career .pf-career-card").count(),3,
     "Career-first portfolio shows precisely Walmart, Autograph, Amazon");
   assert.match(await page.locator("#career").innerText(),/Walmart Global Tech/i);
   assert.match(await page.locator("#career").innerText(),/Autograph/i);
   assert.match(await page.locator("#career").innerText(),/Amazon/i);
   assert.match(await page.locator("#foundations").innerText(),/NIGHTFALL/);
   assert.match(await page.locator("#foundations").innerText(),/ChatGPT.*Claude/s);
   assert((await page.locator("#career").boundingBox()).y <
     (await page.locator("#work").boundingBox()).y,
     "Professional work must be discoverable before research prototypes");
   const clarity=page.locator("#portfolio-questions details");
   assert.equal(await clarity.count(),1,"Career attribution disclosure is present");
   assert.equal(await clarity.getAttribute("open"),null,"Attribution detail stays opt-in");
   await clarity.locator("summary").click();
   assert.match(await clarity.innerText(),/SourceBound work on real-world websites/i);
   assert.match(await clarity.innerText(),/AI models|AI assistants/i);
   assert.match(await clarity.innerText(),/Autograph/i);
   await clarity.locator("summary").click();
   assert.equal(await clarity.getAttribute("open"),null,"Attribution detail collapses without changing research claims");
   const canonicalTotal=await page.evaluate(()=>window.NightfallRegistry.claims.length);
   assert.equal(await page.locator("#pf-live-records .pf-ledger-card").count(),canonicalTotal,
     "Portfolio must include every published canonical claim, no manual copy");
   assert.equal(await page.locator("#pf-live-events li").count(),8,
     "Portfolio should show eight latest dated source events");
   assert.equal(await page.locator('meta[name="robots"]').getAttribute("content"),
     "noindex, nofollow, noarchive","Unlisted page should prohibit indexing");
   assert.equal(await page.locator('.pf-ledger-card[data-claim-id="erdos36"]').count(),1,
     "Known finite claim retained in live intake");
   assert.equal(await page.locator("#approved-findings .pf-five-grid article").count(),5,
     "Five historically owner-approved bounded findings");
   const canonicalMechanisms=await page.evaluate(()=>window.NightfallRegistry.mechanisms.length);
   assert.equal(await page.locator("#pf-mechanism-list .pf-mechanism").count(),canonicalMechanisms,
     "Every canonical mechanism must be projected from the registry");
   assert.match(await page.locator("#pf-mechanism-list").textContent(),/analogy/i,
     "Untested analogy stays explicitly marked");
   assert.match(await page.locator("#process-evaluation").textContent(),/held-out|Blind natural-web/i,
     "Portfolio must show decisive external evaluation gap");
   assert.equal(await page.locator("#pf-search-output .pf-search-result").count(),1,
     "Grounded retriever shows a supported default Werner record");
   assert.match(await page.locator("#pf-search-output").innerText(),/open-premise/i,
     "Conditional evidence dependency is shown as an unresolved typed edge");
   await page.locator('[data-pf-query="Search engine retrieval benchmark"]').click();
   assert.match(await page.locator("#pf-search-status").innerText(),/ABSTAIN/,
     "Unrecorded performance result should fail closed");
   assert.equal(await page.locator("#pf-search-output .pf-search-result").count(),0,
     "Unsupported query must produce no invented evidence cards");
   await page.locator('[data-pf-query="Sidon"]').click();
   assert.equal(await page.locator("#pf-search-output .pf-search-result").count(),1,
     "Exact finite Sidon witness is retrieved by canonical title");
   await page.locator("#pf-search-query").fill("not an existing knowledge graph");
   await page.locator("#pf-search-form button[type=submit]").click();
   assert.match(await page.locator("#pf-search-status").innerText(),/ABSTAIN/,
     "Arbitrary unsupported input must also abstain");
   const deep=page.locator("#deep-research");
   assert.equal(await deep.getAttribute("open"),null,"Long internal appendix starts collapsed");
   await deep.locator("summary").click();
   assert.equal(await deep.getAttribute("open"),"",
     "Source-rich appendix can expand deliberately");
   assert.equal(await page.locator("#approved-findings .pf-five-grid article").count(),5);
   await deep.locator("summary").click();


   await page.goto(origin+"living-paper.html",{waitUntil:"load"});
   assert.equal(await page.locator("#lp-points .lp-point").count(),30,"Living Paper 30 exact coordinates");
   assert.equal(await page.locator("#lp-edge-select option").count(),28,"Living Paper 28 progression constraints");
   await page.locator("#lp-edge-select").selectOption("10");
   await page.locator("#lp-delete").click();
   assert.equal(await page.locator("#lp-points .lp-point.is-on").count(),18,"edge removal constructs 18 survivors");
   assert.match(await page.locator("#lp-output").innerText(),/Uncovered progression constraints: 1 of 28/);
   await page.locator("#lp-run").click();
   assert.match(await page.locator("#lp-output").innerText(),/LOCAL FINITE CHECK PASSED/);
   assert.match(await page.locator("#lp-output").innerText(),/Edge-deletion witnesses checked: 28\/28/);
   assert.equal(await page.locator("#lp-export").isDisabled(),false);
   assert.equal(await page.locator("#lp-history-items article").count(),3,"canonical Sidon evidence history");
   await page.goto(origin+"erdos-paper.html",{waitUntil:"load"});
   assert.equal(await page.locator("#ep-f span").count(),16,"Erdős educational fixture must have 16 heights");
   assert.equal(await page.locator("#ep-g span").count(),16,"Translated complement bars align");
   assert.equal(await page.locator("#ep-product span").count(),16,"Product bars align");
   assert.match(await page.locator("#ep-maximum").innerText(),/0\.505859375/,"Exact small-fixture maximum");
   await page.locator("#ep-lag").evaluate(el=>{el.value="-7";el.dispatchEvent(new Event("input",{bubbles:true}));});
   assert.match(await page.locator("#ep-lag-value").innerText(),/k = -7/);
   await page.locator("#ep-from").selectOption("1");
   await page.locator("#ep-to").selectOption("10");
   await page.locator("#ep-transfer").click();
   assert.match(await page.locator("#ep-message").innerText(),/Exact mass/);
   assert.equal(await page.locator("#ep-export").isDisabled(),true);
   await page.locator("#ep-audit").click();
   assert.match(await page.locator("#ep-output").innerText(),/LOCAL EXACT EXERCISE PASSED/);
   assert.match(await page.locator("#ep-output").innerText(),/61 \/ 61/);
   assert.equal(await page.locator("#ep-export").isDisabled(),false);
   await page.locator("#ep-file").setInputFiles({name:"heights_u70.txt",mimeType:"text/plain",buffer:Buffer.from("invalid witness fixture")});
   await page.locator("#ep-hash-button").click();
   await page.waitForFunction(()=>/BYTE IDENTITY MISMATCH/.test(document.querySelector("#ep-hash-output")?.textContent||""));
   assert.match(await page.locator("#ep-hash-output").innerText(),/BYTE IDENTITY MISMATCH/,"Corrupted full-witness byte identity must fail");
   await page.locator("#ep-reset").click();
   assert.equal(await page.locator("#ep-export").isDisabled(),true);
   assert.match(await page.locator("#ep-maximum").innerText(),/0\.505859375/);
   // Carry the original mathematical claim into an exact obligation, preserve local
   // unreviewed notes, and return to the same claim. Do not silently retarget Frontier.
   await page.goto(origin+"erdos-paper.html",{waitUntil:"load"});
   const investigationLink=page.locator('a[href*="join.html?claim=erdos36"][href*="obligation=0"]').first();
   if(!(await investigationLink.isVisible())) await page.locator("#menu-button").click();
   await investigationLink.click();
   assert.match(new URL(page.url()).search,/claim=erdos36/);
   await page.locator("#cj-workspace").waitFor({state:"visible",timeout:10000});
   assert.equal(await page.locator("#cj-workspace").isVisible(),true,"Claim-specific workspace active");
   assert.match(await page.locator("#cj-duty").innerText(),/131,072-cell witness/);
   assert.equal(await page.locator("#cj-claim").inputValue(),"erdos36");
   assert.equal(await page.locator("#cj-obligation").inputValue(),"0");
   assert.equal(await page.locator("#join-active").isVisible(),false,"Do not auto-assign unrelated frozen task");
   await page.locator("#cj-notes").fill("Repeat signed-shift arithmetic from exact released bytes; verify all lags.");
   await page.locator("#cj-save").click();
   assert.match(await page.locator("#cj-save-status").innerText(),/saved locally/i);
   await page.locator("#cj-obligation").selectOption("2");
   assert.match(await page.locator("#cj-duty").innerText(),/competition input identity/i);
   await page.locator("#cj-notes").fill("Reconstruct the accepted submitted input and exact hash.");
   await page.locator("#cj-save").click();
   assert.match(decodeURIComponent(await page.locator("#cj-submit").getAttribute("href")) , /competition input identity/);
   await page.goto(origin+"passport.html?claim=erdos36",{waitUntil:"load"});
   assert.equal(await page.locator("#passport-open a").count(),4,"Every Erdős open obligation gets a continuation");
   await page.locator('#passport-open a[href*="obligation=0"]').click();
   assert.equal(await page.locator("#cj-obligation").inputValue(),"0");
   assert.match(await page.locator("#cj-notes").inputValue(),/signed-shift arithmetic/);
   await page.goto(origin+"erdos-paper.html",{waitUntil:"load"});
   assert.match(await page.locator(".nf-journey-rail a").first().getAttribute("href"),/claim=erdos36&obligation=0/);
   await page.goto(origin+"living-paper.html",{waitUntil:"load"});
   const sidonInvestigationLink=page.locator('a[href*="join.html?claim=sidon30"][href*="obligation=0"]').first();
   if(!(await sidonInvestigationLink.isVisible())) await page.locator("#menu-button").click();
   await sidonInvestigationLink.click();
   await page.waitForURL(url=>url.pathname.endsWith("/join.html")&&url.searchParams.get("claim")==="sidon30");
   await page.waitForFunction(()=>document.querySelector("#cj-claim")?.value==="sidon30",{timeout:10000});
   assert.equal(await page.locator("#cj-claim").inputValue(),"sidon30");
   assert.match(await page.locator("#cj-duty").innerText(),/Independent external specialist audit/i);
   await page.goto(origin+"join.html?claim=not-a-real-claim&obligation=0#claim-investigation",{waitUntil:"load"});
   assert.equal(await page.locator("#cj-workspace").isVisible(),false,"Invalid claim deep link fails closed");
   assert.equal(await page.locator("#cj-invalid").isVisible(),true);
   assert.equal(await page.locator("#join-active").isVisible(),false,"No fallback to unrelated assignment");
   // Progressive enhancement is an evidence guarantee: identical finite witness
   // coordinates remain visible without JavaScript, not a perpetual loader.
   await page.goto(origin+"new-moon.html",{waitUntil:"load"});
   assert.equal(await page.locator("#sidon-witness .sf-point").count(),30,"30 exact finite points on first view");
   assert.equal(await page.locator("#sidon-witness .sf-point.chosen").count(),17,"17-point subset highlighted");
   assert.equal(await page.locator("#sidon-toggle").isDisabled(),false,"interactivity enabled only after the checker loads");
   const portalManifest=await (await page.request.get(origin+"reproduction-manifest.json")).json();
   assert.equal(portalManifest.claims.length,2,"only exact public finite claims in machine manifest");
   assert.equal(portalManifest.releaseAssets.length,2,"two owner-approved releases only");
   assert.equal(await page.evaluate(()=>window.NightfallRegistry.claimById("erdos36").reproducibility.level),"public","canonical public archive status");
   const noScript=await browser.newPage({javaScriptEnabled:false,viewport:{width:390,height:850}});
   await noScript.goto(origin+"new-moon.html",{waitUntil:"load"});
   assert.equal(await noScript.locator("#sidon-witness .sf-point").count(),30,"no-JS exact witness");
   assert.equal(await noScript.locator("#sidon-witness .sf-point.chosen").count(),17,"no-JS chosen subset");
   assert.equal(await noScript.locator("#sidon-toggle").isDisabled(),true,"no inert pretend interaction");
   await noScript.close();
   await page.goto(origin+"passport.html?claim=erdos36",{waitUntil:"load"});
   assert.equal(await page.locator("#passport-picker a").count(),11,"eleven curated Proof Passports");
   assert.match(await page.locator(".pp-coverage").innerText(),/Eleven curated Proof Passports/);
   await page.goto(origin+"research.html",{waitUntil:"load"});
   assert.match(await page.locator(".archive-coverage").innerText(),/eleven Proof Passports/i);
   // Results -> method -> assignment -> bounded on-site work -> framed tool -> return.
   await page.goto(origin+"join.html",{waitUntil:"load"});
   assert.match(await page.locator("#join-title").innerText(),/See the result/);
   assert.equal(await page.locator(".join-choice").count(),2,"only source-linked frozen open slices are assignable");
   await page.locator(".join-choice").first().locator("button").click();
   assert.match(await page.locator("#join-scope").innerText(),/smallest selected mark in \[1, 184\]/);
   assert.equal(await page.locator("#join-active").isVisible(),true);
   await page.locator("#join-notes").fill("Candidate experiment: compare independent exact maximality replay against the finite browser oracle.");
   await page.locator("#join-values").fill("1, 2, 3, 4, 5, 6, 7, 8, 9");
   await page.locator("#join-run-check").click();
   assert.match(await page.locator("#join-check-output").innerText(),/CANDIDATE REJECTED/);
   assert.match(await page.locator("#join-check-output").innerText(),/PAIR_COLLISION/,"Finite Sidon candidate fails in both local checker paths");
   await page.locator('[data-stage="challenge"]').click();
   assert.equal(new URL(page.url()).pathname,"/join.html","Exact Sidon challenge remains in one workspace");
   assert.match(await page.locator("#join-attack-output").innerText(),/LOCAL_ATTACK_CONTROLS_PASSED/,"Source-bound exact attacks execute");
   assert.match(await page.locator("#join-attack-output").innerText(),/known extendable strong Sidon control: PASS/,"Adversarial nonmaximal control survives");
   assert.equal(await page.locator("#join-export-evidence").isDisabled(),true,"No downloadable scientific evidence until explicitly saved");
   await page.locator('[data-stage="record"]').click();
   assert.match(await page.locator("#join-evidence-status").innerText(),/preserve/i);
   await page.locator("#join-save-evidence").click();
   assert.match(await page.locator("#join-evidence-count").innerText(),/1 preserved/,"One exact candidate persists after human approval");
   const [joinReceipt]=await Promise.all([page.waitForEvent("download"),page.locator("#join-export-evidence").click()]);
   assert.equal(joinReceipt.suggestedFilename(),"NIGHTFALL_N184_source_bound_evidence.json");
   await page.reload({waitUntil:"load"});
   assert.match(await page.locator("#join-evidence-count").innerText(),/1 preserved/,"Source-bound evidence survives reload with local recomputation");
   assert.match(await page.locator("#join-evidence-history").innerText(),/PAIR_COLLISION/,"Explicit rejected candidate persisted for review");
   await page.evaluate(()=>{
     const key="nightfall.journey.v1",v=JSON.parse(localStorage.getItem(key));
     v.evidence["NF-156-184-9"][0].calculation.primary_status="MAXIMAL_FINITE";
     localStorage.setItem(key,JSON.stringify(v));
   });
   await page.reload({waitUntil:"load"});
   assert.match(await page.locator("#join-evidence-count").innerText(),/0 preserved/,"Tampered evidence not trusted after reload");
   assert.match(await page.locator("#join-evidence-status").innerText(),/Rejected 1 altered/,"Corruption is visible to researcher");

   assert.match(await page.locator("#join-github").getAttribute("href"),/issues\/new\?/);
   await page.locator('[data-stage="frame"]').click();
   await page.waitForURL(/orchestrator\.html\?frontier_handoff=1/);
   assert.match(await page.locator("#claim-text").inputValue(),/smallest selected mark in \[1, 184\]/);
   assert.match(await page.locator(".nf-journey-rail").innerText(),/Return to 30-point Sidon \/ exact obligation/,"Last selected explicit claim takes precedence in return rail");
   await page.goto(origin+"join.html#workspace",{waitUntil:"load"});
   assert.match(await page.locator("#join-notes").inputValue(),/independent exact maximality replay/);
   assert.match(await page.locator("#join-yes").innerText(),/Nine distinct integers/);
   await page.locator("#join-interest").selectOption("compute");
   assert.equal(await page.locator(".join-choice").first().getAttribute("data-recommended"),"true");
   assert.match(await page.locator(".join-choice").first().innerText(),/Q7/);
   await page.goto(origin+"frontier.html",{waitUntil:"load"});
   assert.equal(await page.locator(".f-rank").count(),2,"two source-linked finite frontier slices");
   assert.match(await page.locator(".f-rank").first().innerText(),/37/,"transparent deterministic Agent NF rank");
   assert.match(await page.locator("#active-predicate").innerText(),/\[1, 184\]/,"full original N184 branch");
   assert.match(await page.locator("#nf-check-output").innerText(),/Ready for nine integers/);
   await page.locator("#nf-values").fill("1, 2, 3, 4, 5, 6, 7, 8, 9");
   await page.locator("#nf-check").click();
   assert.match(await page.locator("#nf-check-output").innerText(),/Repeated pair sum/,"non-Sidon values rejected");
   await page.locator("#nf-values").fill("1, 2, 6, 13, 26, 28, 36, 42, 45");
   await page.locator("#nf-check").click();
   assert.match(await page.locator("#nf-check-output").innerText(),/not maximal/,"correct finite but nonmaximal controls");
   await page.locator("#nf-near").click();
   await page.locator("#nf-check").click();
   assert.match(await page.locator("#nf-check-output").innerText(),/16, 166/,"source-linked near-candidate remains open");
   await page.locator("#nf-claim").click();
   assert.match(await page.locator("#nf-session-list").innerText(),/CLAIMED/,"local claim recorded");
   await page.locator("#nf-split").click();
   assert.match(await page.locator("#nf-message").innerText(),/Exact partition created/,"split coverage user feedback");
   assert.match(await page.locator("#nf-session-list").innerText(),/\[1, 92\]/,"first exhaustive half");
   assert.match(await page.locator("#nf-session-list").innerText(),/\[93, 184\]/,"second exhaustive half");
   const childLink=await page.locator("#nf-public").getAttribute("href");
   assert(childLink.includes("issues/new")&&childLink.includes("CLAIM%20REQUEST"),"real GitHub request");
   await page.locator("#nf-reference").fill("https://github.com/d3lefts/d3lefts/issues/46");
   await page.locator("#nf-summary").fill("This is a bounded simulated attempt with independent checker absent. It is an unresolved negative research trace.");
   await page.locator("#nf-submit").click();
   assert.match(await page.locator("#nf-submitted").innerText(),/UNREVIEWED/,"no automatic scientific resolution");
   assert.equal(await page.locator("#nf-review-link").isVisible(),true,"review handoff opens");
   const [frontierDownload]=await Promise.all([page.waitForEvent("download"),page.locator("#nf-export").click()]);
   assert.match(frontierDownload.suggestedFilename(),/frontier_local_ledger\.json$/);
   await page.reload({waitUntil:"load"});
   assert.match(await page.locator("#nf-session-list").innerText(),/PROPOSED/,"browser-local reload persists review status");
   const cleanLedger=await page.evaluate(()=>{
     const saved=JSON.parse(localStorage.getItem("nightfall_nf_frontier_local_v1"));
     return {schema:"nightfall-frontier-local-evidence-v1",snapshot:saved.version,reviewStatus:"unreviewed",tasks:saved.tasks};
   });
   const modifiedLedger=structuredClone(cleanLedger);
   modifiedLedger.tasks.find(t=>t.parentId==="NF-156-184-9").lo+=1;
   await page.locator("#nf-import-file").setInputFiles({name:"modified.json",mimeType:"application/json",buffer:Buffer.from(JSON.stringify(modifiedLedger))});
   // FileReader validation is asynchronous; require the exact fail-closed verdict once ready.
   await page.waitForFunction(()=>document.querySelector("#nf-message")?.textContent?.includes("Frontier import refused"),null,{timeout:7000});
   assert.match(await page.locator("#nf-message").innerText(),/Frontier import refused/);
   assert.match(await page.locator("#nf-progress").innerText(),/2 unresolved leaf obligations/);
   page.once("dialog",d=>d.accept());
   await page.locator("#nf-reset").click();
   assert.match(await page.locator("#nf-session-list").innerText(),/NO LOCAL ASSIGNMENTS/);
   page.once("dialog",d=>d.accept());
   const [preRestoreBackup]=await Promise.all([
      page.waitForEvent("download"),
      page.locator("#nf-import-file").setInputFiles({name:"verified.json",mimeType:"application/json",buffer:Buffer.from(JSON.stringify(cleanLedger))})
   ]);
   assert.match(preRestoreBackup.suggestedFilename(),/frontier_local_ledger\.json$/);
   assert.match(await page.locator("#nf-session-list").innerText(),/PROPOSED/);
   assert.match(await page.locator("#nf-progress").innerText(),/2 unresolved leaf obligations/);

   await page.locator('#nf-tool-links a[href="orchestrator.html"]').click();
   await page.waitForURL(/orchestrator\.html/);
   assert.match(await page.locator("#claim-text").inputValue(),/smallest selected mark in \[1, 184\]/,"exact scope transferred");
   assert.match(await page.locator("#orch-message").innerText(),/editable fields/,"user-reviewed handoff");
   assert.equal(await page.locator("#orch-export").isDisabled(),true,"no autonomous dispatch or proof promotion");
   // Exact Frontier source-to-Claim-Lab user journey, with explicit approval.
   await page.goto(origin+"frontier.html",{waitUntil:"load"});
   assert.match(await page.locator("#nf-progress").innerText(),/2 unresolved leaf obligations/,"split leaf progress survives reload");
   assert.equal(await page.locator("#nf-import").isVisible(),true,"audited backup restore is available");
   const packet=await page.evaluate(()=>window.NFFrontier.packet(window.NFFrontier.split(window.NFFrontier.rootTask(window.NFFrontier.ITEMS[0]))[0]));
   assert.equal(packet.scope,"smallest selected mark in [1, 92]");
   const forged=await page.evaluate(p=>{
     try{window.NFFrontier.validatePacket({...p,hi:p.hi+1});return "accepted"}catch(e){return e.message}
   },packet);
   assert.match(forged,/altered/,"Frontier rejects a forged branch interval");
   page.once("dialog",dialog=>dialog.accept());
   await page.locator('#nf-tool-links a[href="claim-lab.html"]').click();
   await page.waitForURL(/claim-lab\.html/);
   assert.match(await page.locator(".claimCard").filter({hasText:"Frontier /"}).first().innerText(),/Frontier/,"Claim Lab received explicit Frontier transfer");
   assert.match(await page.locator(".claimCard").filter({hasText:"Frontier /"}).first().innerText(),/Conjecture/,"import cannot promote proof tier");
   assert.equal(await page.evaluate(()=>JSON.parse(localStorage.getItem("nightfall_claim_lab_v1")).claims.some(c=>c.frontierId==="NF-156-184-9"&&c.status===0)),true,"Frontier provenance preserved");
   assert.equal(await page.evaluate(()=>sessionStorage.getItem("nightfall.frontier.claimlab.v1")),null,"one-shot handoff consumed");
   const countBefore=await page.evaluate(()=>JSON.parse(localStorage.getItem("nightfall_claim_lab_v1")).claims.length);
   await page.evaluate(p=>sessionStorage.setItem("nightfall.frontier.claimlab.v1",
     JSON.stringify({...p,lo:p.lo+1})),packet);
   await page.goto(origin+"claim-lab.html?frontier_handoff=1",{waitUntil:"load"});
   assert.match(await page.locator("#toast").innerText(),/Frontier handoff refused/);
   assert.equal(await page.evaluate(()=>JSON.parse(localStorage.getItem("nightfall_claim_lab_v1")).claims.length),countBefore);
   const existingPacket=await page.evaluate(()=>window.NFFrontier.packet(window.NFFrontier.rootTask(window.NFFrontier.ITEMS[0])));
   await page.evaluate(p=>sessionStorage.setItem("nightfall.frontier.claimlab.v1",JSON.stringify(p)),existingPacket);
   await page.goto(origin+"claim-lab.html?frontier_handoff=1",{waitUntil:"load"});
   assert.match(await page.locator("#toast").innerText(),/already imported/);
   assert.equal(await page.evaluate(()=>JSON.parse(localStorage.getItem("nightfall_claim_lab_v1")).claims.length),countBefore);


  }
  await page.goto(origin+"discovery.html",{waitUntil:"load"});
  assert.equal(await page.locator(".context h1").innerText(),"Minimum overlap · EA #36","Discovery Engine initial project");
  await page.locator('[data-tab="experiments"]').first().click();
  await page.locator("#prediction").fill("Finite toy max <= 3");
  await page.locator('[data-act="run"]').first().click();
  assert.equal(await page.locator(".evidence").count(),1,"Discovery experiment saved");
  assert.match(await page.locator(".audit-flags").innerText(),/DIRECT REPLAY PASS/,"Exact second-path replay");
  await page.locator("[data-replay]").first().click();
  await page.locator("[data-tab=package]").first().click();
  const [zipDownload]=await Promise.all([page.waitForEvent("download"),page.locator("[data-act=export]").first().click()]);
  assert.match(zipDownload.suggestedFilename(),/\.zip$/,"Exported ZIP");
  const engineOverflow=await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth);
  assert.ok(engineOverflow<=3,"Discovery overflow: "+engineOverflow+" at "+width);
  await page.locator('[data-project="sidon"]').click();
  await page.locator('[data-tab="experiments"]').first().click();
  await page.locator("#prediction").fill("Sidon original proof certificate should survive independent review");
  await page.locator('[data-act="run"]').first().click();
  assert.equal(await page.locator(".evidence").count(),1,"Sidon external research manifest saved");
  assert.match(await page.locator(".evidence").innerText(),/EXTERNAL RUN PENDING/,"No invented mathematical result");
  assert.equal(await page.locator(".portfolio").count(),3,"Only original research presets shown");
  if(width===390){
   // Frontier → Discovery is one research journey, with separate exact research responsibilities.
   await page.goto(origin+"frontier.html",{waitUntil:"load"});
   assert.equal(await page.locator('#nf-tool-links a[href="discovery.html"]').count(),1);
   await page.locator("#nf-session-list .f-session-item button").nth(1).click();
   assert((await page.locator("#active-predicate").innerText()).includes("[1, 92]"));
   page.once("dialog",dialog=>dialog.accept());
   await page.locator('#nf-tool-links a[href="discovery.html"]').click();
   await page.waitForURL(url=>url.pathname.endsWith("/discovery.html"));
   assert((await page.locator(".context h1").innerText()).includes("Frontier / Erdős #156"));
   assert.equal(await page.locator(".portfolio").count(),4,"Imported branch is isolated from the three published demonstration projects");
   const record=await page.evaluate(()=>{
    const state=JSON.parse(localStorage.getItem("nightfall.discovery.v1"));
    return state.projects.find(p=>p.frontier?.assignmentId==="NF-156-184-9/1-92");
   });
   assert(record,"The canonical child interval must survive the transfer");
   assert.equal(record.frontier.scope,"smallest selected mark in [1, 92]");
   assert.equal(record.mode,"external","No built-in solver for unrelated problem");
   assert.equal(record.runs.length,0,"Neither an experiment nor a mathematical certificate was invented");
   assert.match(record.status,/Unreviewed/);
   assert.match(record.contract.threshold,/45 unordered sums/);
   assert.equal(await page.evaluate(()=>sessionStorage.getItem("nightfall.frontier.discovery.v1")),null,"Single-use handoff consumed");
   const canonical=await page.evaluate(()=>window.NFFrontier.packet(
      window.NFFrontier.split(window.NFFrontier.rootTask(window.NFFrontier.ITEMS[0]))[0]));
   const previous=await page.evaluate(()=>JSON.parse(localStorage.getItem("nightfall.discovery.v1")).projects.length);
   await page.evaluate(p=>sessionStorage.setItem("nightfall.frontier.discovery.v1",JSON.stringify({...p,hi:p.hi+1})),canonical);
   await page.goto(origin+"discovery.html?frontier_handoff=1",{waitUntil:"load"});
   assert.match(await page.locator("#toast").innerText(),/Frontier handoff refused/);
   assert.equal(await page.evaluate(()=>JSON.parse(localStorage.getItem("nightfall.discovery.v1")).projects.length),previous,"Forged interval preserved the exact workspace");
   await page.evaluate(p=>sessionStorage.setItem("nightfall.frontier.discovery.v1",JSON.stringify(p)),canonical);
   await page.goto(origin+"discovery.html?frontier_handoff=1",{waitUntil:"load"});
   assert.match(await page.locator("#toast").innerText(),/already in Discovery/);
   assert.equal(await page.evaluate(()=>JSON.parse(localStorage.getItem("nightfall.discovery.v1")).projects.length),previous,"Duplicate frozen branch cannot create two portfolios");

   await page.goto(origin+"index.html",{waitUntil:"load"});
   assert.equal(await page.locator('#work[href="research.html"]').count(),1,"Compact homepage links directly to research library");
   await page.goto(origin+"research-overview.html#work",{waitUntil:"load"});
   assert.equal(await page.locator("#work.sf-library-invite").count(),1,"owner-curated full research library invitation retained in detailed overview");
   assert.equal(await page.locator('#work a[href="research.html"]').count(),1,"full research library entry");
   assert.equal(await page.locator('#work a[href="passport.html"]').count(),1,"separate original proof passport entry");
  }
  if(width===390){
    await page.goto(origin+"research.html",{waitUntil:"load"});
    assert.equal(await page.locator(".atlas-card:visible").count(),40,"40 curated research entries");
    await page.locator('[data-atlas-filter="quantum"]').click();
    assert.equal(await page.locator(".atlas-card:visible").count(),4,"four distinct quantum source entries");
    await page.locator('[data-atlas-filter="all"]').click();
    await page.locator("#atlas-search").fill("SourceBound evidence prototype");
    assert.equal(await page.locator(".atlas-card:visible").count(),1,"library source search");
    await page.locator("#atlas-search").fill("");
    assert.equal(await page.locator(".atlas-card:visible").count(),40,"40-entry library filter reset");
    await page.locator("#atlas-evidence").selectOption("conditional");
    assert.equal(await page.locator(".atlas-card:visible").count(),6,"conditional evidence-tier filter");
    await page.locator('[data-atlas-filter="quantum"]').click();
    const intersection=await page.locator(".atlas-card:visible").count();
    assert.ok(intersection>0&&intersection<=6,"combined field and evidence filter");
    await page.locator('[data-atlas-filter="all"]').click();
    await page.locator("#atlas-evidence").selectOption("all");
    assert.equal(await page.locator(".atlas-card:visible").count(),40,"evidence tiers reset");
    await page.locator("body").click({position:{x:5,y:5}});
    await page.keyboard.press("/");
    assert.equal(await page.locator("#atlas-search").evaluate(el=>document.activeElement===el),true,"keyboard search focus");
    await page.locator("#atlas-search").fill("no-such-entry");
    assert.equal(await page.locator(".atlas-card:visible").count(),0,"library empty search");
    await page.keyboard.press("Escape");
    assert.equal(await page.locator(".atlas-card:visible").count(),40,"keyboard search reset");
  }
  if(width===390){
    await page.goto(origin+"referee.html",{waitUntil:"load"});
    assert.equal(await page.locator("#run-overlap").count(),1,"Referee overlap verifier controls");
    assert.equal(await page.locator("#run-sidon").count(),1,"Referee Sidon verifier controls");
    await page.locator("#run-overlap").click();
    assert.match(await page.locator("#result").innerText(),/EXACT MAXIMUM|Finite witness survives|Local evidence remains open/i,"Referee bounded exact overlap result");
    assert.ok((await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth))<=3,"Referee mobile overflow");
  }
  if(width===390){
    await page.goto(origin+"claim-lab.html",{waitUntil:"load"});
    await page.evaluate(()=>localStorage.removeItem("nightfall_claim_lab_v1"));
    await page.reload({waitUntil:"load"});
    assert.equal(await page.locator(".demoNotice").count(),1,"Claim Lab demo explicitly labeled");
    assert.equal(await page.locator('[data-tab="claims"]').count(),1,"Claim Lab standalone navigation");
    await page.locator("#newClaimBtn").click();
    await page.locator("#claimTitle").fill("Owner storage-preservation fixture");
    await page.locator("#claimStatus").selectOption("3");
    await page.locator("#claimForm button[type=submit]").click();
    await page.locator('[data-tab="audit"]').click();
    await page.waitForFunction(()=>document.querySelector("#sectionCrumb")?.textContent==="Audit queue");
    const auditText=await page.locator("#content").innerText();
    assert.match(auditText,/Missing artifact reference/,"manual label cannot bypass missing artifact");
    assert.match(auditText,/Missing \/ invalid SHA-256 digest/,"missing digest remains flagged");
    assert.match(auditText,/Proof and checker reference missing/,"missing theorem proof remains flagged");
    const beforeReload=await page.evaluate(()=>localStorage.getItem("nightfall_claim_lab_v1"));
    assert.ok(beforeReload?.includes("Owner storage-preservation fixture"),"saved workspace is in localStorage");
    await page.reload({waitUntil:"load"});
    await page.locator('[data-tab="claims"]').click();
    assert.match(await page.locator("#content").innerText(),/Owner storage-preservation fixture/,"saved claim survives reload");
    assert.equal(await page.evaluate(()=>localStorage.getItem("nightfall_claim_lab_v1")),beforeReload,"reload does not rewrite stored workspace");
    const [backup]=await Promise.all([page.waitForEvent("download"),page.locator("#exportBtn").click()]);
    assert.match(backup.suggestedFilename(),/^NIGHTFALL_claim_lab_backup_.*\.json$/,"downloadable JSON backup");
    assert.ok((await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth))<=3,"Claim Lab mobile overflow");
  }
  if(width===390){
    // Genuine user-directed Referee → Claim Lab → Discovery finite-evidence handoff.
    // Browser prompts explicitly authorize each separate transition.
    await page.goto(origin+"referee.html?domain=sidon",{waitUntil:"load"});
    await page.locator("#run-sidon").click();
    await page.waitForFunction(()=>document.querySelector("#send-claim-lab")?.disabled===false);
    await page.locator("#send-claim-lab").click();
    await page.waitForURL(/claim-lab\.html/);
    // Strict Evidence Bridge v0: no native confirm; a separate read-only preview.
    await page.locator("#bridgeMask").waitFor({state:"visible"});
    assert.match(await page.locator("#bridgeMeta").innerText(),/Scientific review: unreviewed/);
    const beforeReceipt=await page.evaluate(()=>localStorage.getItem("nightfall_claim_lab_v1"));
    assert.equal(await page.locator("#sendDiscovery").isDisabled(),true,"No Discovery handoff before consent");
    const [preReceiptBackup]=await Promise.all([
      page.waitForEvent("download"),page.locator("#bridgeApprove").click()
    ]);
    assert.match(preReceiptBackup.suggestedFilename(),/PRE_BRIDGE/);
    const afterReceipt=await page.evaluate(()=>localStorage.getItem("nightfall_claim_lab_v1"));
    assert.notEqual(afterReceipt,beforeReceipt,"Explicit approval creates one new record");
    const parsedReceipt=JSON.parse(afterReceipt);
    assert.equal(parsedReceipt.experiments.at(-1).status,"tested");
    assert.equal(parsedReceipt.experiments.at(-1).claimId,"","Finite receipt remains unassigned");
    assert.match(parsedReceipt.experiments.at(-1).result,/UNREVIEWED/);
    assert.ok(await page.locator("#sendDiscovery").isEnabled());
    // Explicit human consent for the second, independent Discovery import.
    page.once("dialog",async dialog=>{
      assert.match(dialog.message(),/Source SHA-256.*negative controls agree/,"Discovery discloses finite source replay");
      await dialog.accept();
    });
    await page.locator("#sendDiscovery").click();
    await page.waitForURL(url=>url.pathname.endsWith("/discovery.html"));
    await page.waitForFunction(()=>document.querySelector(".panel.evidence")?.textContent?.includes("LOCAL FINITE REPLAY"),null,{timeout:20000});
    const finiteLedger=await page.locator(".panel.evidence").first().innerText();
    assert.match(finiteLedger,/LOCAL FINITE REPLAY/,"Discovery distinguishes local replay");
    assert.match(finiteLedger,/INPUT HASH MATCH/,"Discovery records exact source fingerprint");
    assert.match(finiteLedger,/INDEPENDENT REVIEW OPEN/,"No external proof promotion");
    const beforeTamper=await page.evaluate(()=>JSON.parse(localStorage.getItem("nightfall.discovery.v1")).projects.find(p=>p.id==="sidon").runs.length);
    await page.evaluate(()=>{
      const fake={format:"nightfall-referee-receipt-v1",version:"1.0.0",domain:"weak-sidon-4-5-finite",
        source:{points:["1","2","3"],subset:["1","2"]},claimedMaximum:2,
        inputSha256:"0".repeat(64),result:{status:"FINITE_CHECK_PASSED"},
        negativeControls:{understatedMaximumRejected:true,corruptedSubsetRejected:true},
        verdict:"FINITE_CHECK_PASSED"};
      sessionStorage.setItem("nightfall.discovery.pending.v1",JSON.stringify(fake));
    });
    await page.goto(origin+"discovery.html?referee_handoff=1",{waitUntil:"load"});
    await page.waitForFunction(()=>document.querySelector("#toast")?.textContent?.includes("rejected"));
    const afterTamper=await page.evaluate(()=>JSON.parse(localStorage.getItem("nightfall.discovery.v1")).projects.find(p=>p.id==="sidon").runs.length);
    assert.equal(afterTamper,beforeTamper,"Forged input SHA-256 must never create a research run");
  }
  if(width===390){
    await page.goto(origin+"agenda.html",{waitUntil:"load"});
    assert.equal(await page.locator("#agenda-list .research-proposal:visible").count(),10,"ten proposals");
    for(const cat of ["mathematics","quantum","super-intelligence","safety","systems"]){
      await page.locator('[data-agenda-filter="'+cat+'"]').click();
      assert.equal(await page.locator("#agenda-list .research-proposal:visible").count(),2,cat+" has two proposed studies");
    }
    await page.locator('[data-agenda-filter="all"]').click();
    await page.locator("#agenda-search").fill("SourceBound");
    assert.equal(await page.locator("#agenda-list .research-proposal:visible").count(),1,"SourceBound search");
    await page.locator("#agenda-search").fill("");
    assert.equal(await page.locator("#agenda-list .research-proposal:visible").count(),10,"agenda search reset");
  }
  if(width===390 || width===1280){
    await page.goto(origin+"passport.html?claim=outdated-claim-id",{waitUntil:"load"});
    assert.equal(await page.locator("#passport-unknown").isVisible(),true,"Unknown proof claim explicitly reported");
    assert.match(await page.locator("#passport-unknown").innerText(),/outdated-claim-id/,"Stale claim identifier shown for diagnosis");
    assert.match(await page.locator("#passport-title").innerText(),/Sidon/i,"Default example is disclosed");
    assert.equal(new URL(page.url()).searchParams.get("claim"),"outdated-claim-id","Stale link remains diagnosable");
    await page.locator("#passport-picker a[href='passport.html?claim=werner']").click();
    assert.equal(await page.locator("#passport-unknown").isVisible(),false,"Valid Passport clears warning");
    assert.match(await page.locator(".pp-coverage").innerText(),/Eleven curated Proof Passports, 40 research dossiers/,"Passports explain editorial coverage");
    await page.goto(origin+"index.html",{waitUntil:"load"});
    assert.equal(await page.locator("html").getAttribute("data-nf-experience"),"archive","NULL FIELD is its own document");
    assert.equal(await page.locator(".nf-experience-archive .hero-actions a").count(),2,"Active research offers direct theorem sources");
    assert.equal(await page.locator(".nf-experience-archive .hero-actions a").first().isVisible(),true,"Active research is visible in its own document");
    assert.equal(await page.locator(".nf-experience-underbelly").count(),0,"No duplicate theme fragments in NULL FIELD");
    assert.equal(await page.locator("main > section").count(),6,"Compact front door");
    assert.equal(await page.locator(".flagship-context").count(),0,"Detailed evidence is not duplicated on the compact home");
    await page.locator(".nf-theme-toggle").click();
    await page.waitForURL("**/new-moon.html");
    assert.equal(await page.locator("html").getAttribute("data-nf-experience"),"moon","Toggle opens a separate New Moon document");
    assert.equal(await page.locator(".moon-hero-actions a").count(),2,"NEW MOON has archival and evidence paths");
    assert.equal(await page.locator("#archived-records .moon-ledger-row").count(),5,"Five historically scoped archived research records");
    assert.equal(await page.locator("#archived-records a[href='erdos-paper.html']").count(),1,"Archived Erdős record links to its exact witness");
    assert.equal(await page.locator(".flagship-context").count(),0,"Current-work card layout is absent from NEW MOON");
    await page.locator(".nf-theme-toggle").click();
    await page.waitForURL("**/index.html");

    await page.locator('a[href="research-overview.html#flagships"]').click();
    assert.equal(await page.locator(".flagship-context").count(),5,"Preserved five scoped supporting research explanations");
    assert.match(await page.locator(".flagship-context").first().innerText(),/lower bound|dimension|influence/i,"Active influence evidence interpreted");
    await page.goto(origin+"research.html",{waitUntil:"load"});
    assert.match(await page.locator(".archive-coverage").innerText(),/40 research records.*Eleven detailed claim passports.*Five separately approved finite findings/s,"Library explains record hierarchy");
    await page.goto(origin+"atlas.html",{waitUntil:"load"});
    assert.match(await page.locator(".rs-coverage").innerText(),/eleven claims represent a library of 40 documents/i,"Atlas explains limited canonical graph");
  }
  if(width===390 || width===1280){
    await page.goto(origin+"desk.html?claim=phase",{waitUntil:"load"});
    assert.equal(await page.locator(".desk-claim-button").count(),11,"Eleven curated research claims visible");
    assert.match(await page.locator(".desk-detail-heading").innerText(),/finite-field reconstruction/i,"Deep link selects finite-field claim");
    assert.equal(await page.locator(".desk-dimension").count(),4,"Four independently scoped evidence dimensions");
    await page.locator("#desk-filter").selectOption("conditional");
    assert.equal(await page.locator(".desk-claim-button").count(),4,"Conditional claims separated by evidence level");
    await page.locator("#desk-filter").selectOption("all");
    await page.locator("#desk-search").fill("Werner");
    assert.equal(await page.locator(".desk-claim-button").count(),1,"Title search filters");
    await page.locator("#desk-search").fill("");
    await page.locator(".desk-open-row .desk-add").first().click();
    assert.match(await page.locator("#desk-count").innerText(),/1 step/,"Open obligation pinned");
    assert.equal(await page.locator("#desk-session-shortcut").isVisible(),true,"Selected task exposes quick session jump");
    assert.match(await page.locator("#desk-session-shortcut").innerText(),/1 selected check/,"Quick jump counts selected tasks");
    await page.locator("#desk-session-shortcut").click();
    assert.equal(new URL(page.url()).hash,"#session","Quick jump moves to session anchor");
    await page.locator("#desk-notes").fill("Check a source lemma with a second proof path.");
    await page.reload({waitUntil:"load"});
    assert.equal(await page.locator(".desk-queue-row").count(),1,"Local session queue survives reload");
    assert.match(await page.locator("#desk-notes").inputValue(),/second proof path/,"Session notes persist");
    assert.match(await page.locator(".desk-detail-heading").innerText(),/finite-field reconstruction/i,"Deep link remains selected");
    await page.locator(".desk-queue-row input[type=checkbox]").check();
    assert.match(await page.locator("#desk-count").innerText(),/1 marked complete/,"Local completion only");
    const [handoff]=await Promise.all([page.waitForEvent("download"),page.locator("#desk-export-md").click()]);
    assert.equal(handoff.suggestedFilename(),"NIGHTFALL_research_session.md","Markdown research handoff");
    const [receipt]=await Promise.all([page.waitForEvent("download"),page.locator("#desk-export-json").click()]);
    assert.equal(receipt.suggestedFilename(),"NIGHTFALL_research_session.json","Portable JSON session");
    page.once("dialog",dialog=>dialog.accept());
    await page.locator("#desk-clear").click();
    assert.equal(await page.locator(".desk-queue-row").count(),0,"Explicit local session clearing");
    assert.equal(await page.locator("#desk-session-shortcut").isVisible(),false,"Session shortcut hides with an empty queue");
    assert.ok((await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth))<=3,"Research Desk fits viewport");
  }
  if(width===390 || width===1280){
    await page.goto(origin+"exact-research.html#guided-replay",{waitUntil:"load"});
    assert.equal(await page.locator("#guided-replay .rt-stage").count(),5,"Five-stage source-to-replay-and-registration journey");
    assert.match(await page.locator("#guided-replay").innerText(),/30-POINT SIDON/,"Original finite scope remains visible");
    assert.ok((await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth))<=3,"Guided research journey fits viewport");
    await page.locator('#guided-replay a[href="referee.html?domain=sidon#workbench"]').first().click();
    await page.waitForURL(/referee\.html\?domain=sidon/);
    assert.equal(await page.locator("#tab-sidon").getAttribute("aria-selected"),"true","Guided replay selects Sidon domain");
    assert.equal(await page.locator("#pane-sidon").isVisible(),true,"Sidon witness editor visible");
    assert.equal(await page.locator("#run-sidon").count(),1,"Witness verifier available");
    await page.goto(origin+"referee.html?domain=unexpected",{waitUntil:"load"});
    assert.equal(await page.locator("#tab-overlap").getAttribute("aria-selected"),"true","Unrecognized domain does not affect default selection");
  }
  if(width===390 || width===1280){
    await page.goto(origin+"exact-research.html",{waitUntil:"load"});
    await page.locator("#sharpness-run").click();
    await page.waitForFunction(()=>document.querySelector("#sharpness-output")?.textContent?.includes("FINITE_EXAMPLE_CHECK_PASSED"));
    assert.match(await page.locator("#sharpness-output").innerText(),/40,920 checked/,"All 33-point four-mark strict difference checks");
    assert.match(await page.locator("#sharpness-output").innerText(),/h\(B ∪ X\) = 19/,"Correct exact sharpness witness bound");
    const [sharpnessReceipt]=await Promise.all([page.waitForEvent("download"),page.locator("#sharpness-export").click()]);
    assert.equal(sharpnessReceipt.suggestedFilename(),"NIGHTFALL_SIDON_SHARPNESS_RECEIPT.json","Evidence scope receipt exported");
    await page.locator("#sharpness-offset").fill("0");
    await page.locator("#sharpness-run").click();
    await page.waitForFunction(()=>document.querySelector("#sharpness-output")?.textContent?.includes("NO_CERTIFICATE_FOR_SELECTED_INPUT"));
    assert.match(await page.locator("#sharpness-output").innerText(),/\(4,5\) four-point condition: FAIL/,"Negative control rejects invalid offset");
    await page.locator("#sharpness-reset").click();
    assert.equal(await page.locator("#sharpness-export").isDisabled(),true,"Reset clears prior evidence");
    await page.locator("#werner-run").click();
    assert.ok((await page.locator("#werner-output").innerText()).includes('"qExact": "-3/16"'),"Rank-three obstruction exact value");
    assert.match(await page.locator("#werner-output").innerText(),/"rankAtMostTwo": false/,"Rank-three scope fence");
    await page.locator("#werner-rank2").click();
    assert.ok((await page.locator("#werner-output").innerText()).includes('"qExact": "7/2"'),"Rank-two Lemnis physical form");
    const [wm]=await Promise.all([page.waitForEvent("download"),page.locator("#werner-export").click()]);
    assert.equal(wm.suggestedFilename(),"NIGHTFALL_werner_exact_receipt.json","Portable exact Werner receipt");
    await page.locator("#field-run").click();
    assert.match(await page.locator("#field-output").innerText(),/"phaseOrbits": 4/,"F25 independent phase ambiguity");
    await page.locator("#field-ambiguous").click();
    assert.match(await page.locator("#field-output").innerText(),/"phaseOrbits": 157/,"Zero-information adversarial control");
    await page.locator("#werner-input").fill("invalid-json");
    await page.locator("#werner-run").click();
    assert.match(await page.locator("#werner-output").innerText(),/Input rejected/,"Malformed witness rejected");
    assert.equal(await page.locator("#werner-export").isDisabled(),true,"Invalid input cannot export stale certificate");
    assert.ok((await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth))<=3,"Exact workbench overflow");
  }
  if(width===390 || width===1280){
    await page.goto(origin+"adversary.html?domain=sidon",{waitUntil:"load"});
    assert.equal(await page.locator("#domain").inputValue(),"sidon","Adversary domain deep-link");
    await page.locator("#run-attack").click();
    await page.waitForFunction(()=>document.querySelector("#result")?.textContent?.includes("COUNTEREXAMPLE_FOUND"));
    assert.match(await page.locator("#result").innerText(),/1,\s*2,\s*3,\s*5/,"Exact (4,5) counterexample visible");
    assert.match(await page.locator("#result").innerText(),/MISSING DEFENSES/i,"Missing provenance visible");
    const [adversaryReceipt]=await Promise.all([page.waitForEvent("download"),page.locator("#export-attack").click()]);
    assert.equal(adversaryReceipt.suggestedFilename(),"nightfall-imaginary-adversary-v1.json","Scoped local attack receipt exported");
    await page.locator("#property").selectOption("weak-sidon");
    await page.locator("#run-attack").click();
    await page.waitForFunction(()=>document.querySelector("#result")?.textContent?.includes("NO_COUNTEREXAMPLE_IN_TESTED_SCOPE"));
    assert.match(await page.locator("#result").innerText(),/proves no universal assertion/,"No false proof promotion");
    await page.locator("#domain").selectOption("overlap");
    await page.locator("#load-fixture").click();
    await page.locator("#run-attack").click();
    await page.waitForFunction(()=>document.querySelector("#result")?.textContent?.includes("COUNTEREXAMPLE_FOUND"));
    assert.match(await page.locator("#result").innerText(),/EXACT SIGNED-LAG MAXIMUM/,"Exact overlap falsifier displayed");
    await page.locator("#domain").selectOption("general");
    await page.locator("#run-attack").click();
    await page.waitForFunction(()=>document.querySelector("#result")?.textContent?.includes("INCONCLUSIVE"));
    assert.equal(await page.locator("#export-attack").isDisabled(),false,"Adversarial brief exported without theorem status");
    assert.ok((await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth))<=3,"Adversary fits viewport "+width);
  }
  if(width===390 || width===1280){
    await page.goto(origin+"referee.html?domain=sidon",{waitUntil:"load"});
    await page.locator("#sidon-points").fill("1, 2, 3, 5");
    await page.locator("#send-to-adversary").click();
    await page.waitForURL(/adversary\.html.*companion_handoff=1/);
    assert.match(await page.locator("#handoff-note").innerText(),/UNREVIEWED/,"Only unreviewed Referee input transferred");
    assert.equal(await page.locator("#points").inputValue(),"1, 2, 3, 5","Sidon marks are identical in Adversary");
    assert.equal(await page.locator("#export-attack").isDisabled(),true,"Import cannot inherit any finite certificate");
    await page.locator("#run-attack").click();
    await page.waitForFunction(()=>document.querySelector("#result")?.textContent?.includes("COUNTEREXAMPLE_FOUND"));
    await page.locator("#property").selectOption("weak-sidon");
    await page.locator("#send-to-referee").click();
    assert.match(await page.locator("#handoff-note").innerText(),/TRANSFER REFUSED/,"Distinct Sidon predicates cannot silently transfer");
    await page.locator("#property").selectOption("four-five");
    await page.locator("#send-to-referee").click();
    await page.waitForURL(/referee\.html.*companion_handoff=1/);
    assert.match(await page.locator("#companion-handoff-note").innerText(),/explicit classical Sidon subset/,"Referee demands fresh maximal-subset obligations");
    assert.equal(await page.locator("#sidon-points").inputValue(),"1, 2, 3, 5");
    assert.equal(await page.locator("#sidon-subset").inputValue(),"","No invented subset");
    assert.equal(await page.locator("#sidon-max").inputValue(),"","No invented finite maximum");
    assert.equal(await page.locator("#export-receipt").isDisabled(),true,"No verifier status imported");

    await page.goto(origin+"referee.html?domain=overlap",{waitUntil:"load"});
    const original=await page.locator("#overlap-heights").inputValue();
    await page.locator("#send-to-adversary").click();
    await page.waitForURL(/adversary\.html.*companion_handoff=1/);
    assert.equal(await page.locator("#heights").inputValue(),original,"Finite overlap input identical after companion transfer");
    assert.equal(await page.locator("#domain").inputValue(),"overlap");
    assert.equal(await page.locator("#export-attack").isDisabled(),true);
    await page.locator("#run-attack").click();
    await page.waitForFunction(()=>!document.querySelector("#export-attack")?.disabled);
    assert.equal(await page.locator("#export-attack").isDisabled(),false,"Attack requires its own Run action");
    await page.locator("#send-to-referee").click();
    await page.waitForURL(/referee\.html.*companion_handoff=1/);
    assert.equal(await page.locator("#overlap-heights").inputValue(),original,"Referee original input restored by a fresh input-only transfer");
    assert.equal(await page.locator("#send-claim-lab").isDisabled(),true,"Attack cannot promote evidence in Claim Lab");
    assert.match(await page.locator("#companion-handoff-note").innerText(),/UNREVIEWED/);
  }
  if(width===390 || width===1280){
    await page.goto(origin+"living-investigation.html",{waitUntil:"load"});
    assert.match(await page.locator("#next-question").innerText(),/15 cyclic positions \/ 6 marks/,"Seed mathematical question visible");
    assert.equal(await page.locator("#candidate-choice").inputValue(),"15:6","Initial candidate is fixed");
    assert.equal(await page.locator("#export").isDisabled(),true,"No evidence before approval");
    await page.locator("#run-one").click();
    assert.match(await page.locator("#step-label").innerText(),/1 \/ 12/);
    assert.match(await page.locator("#history").innerText(),/UI-recorded approval/,"Human approval is recorded");
    assert.match(await page.locator("#next-question").innerText(),/16 cyclic positions \/ 6 marks/,"Loop proposes adjacent experiment");
    await page.locator("#run-one").click();
    assert.match(await page.locator("#step-label").innerText(),/2 \/ 12/);
    assert.match(await page.locator("#history").innerText(),/LOCAL_PREDICTION_FALSIFIED/,"Local prediction explicitly falsified");
    assert.match(await page.locator("#history").innerText(),/Exact finite minimax: 3/,"Exact minimum visible");
    assert.match(await page.locator("#residues").innerText(),/PREDICTION_FALSIFIED/,"Surprise preserved");
    assert.match(await page.locator("#audit-label").innerText(),/LOCAL REPLAY PASS/,"Deterministic replay visible");
    assert.match(await page.locator("#budget-metrics").innerText(),/APPROVED EXPERIMENTS[\s\S]*2 \/ 12/,"Approval budget visible");
    const [pilotReceipt]=await Promise.all([page.waitForEvent("download"),page.locator("#export").click()]);
    assert.equal(pilotReceipt.suggestedFilename(),"nightfall-living-investigation-v1.json");
    await page.evaluate(()=>{
      const key="nightfall.living-investigation.v1",saved=JSON.parse(localStorage.getItem(key));
      saved.records[1].decision.source="RECOMMENDED_FAKE";
      localStorage.setItem(key,JSON.stringify(saved));
    });
    await page.reload({waitUntil:"load"});
    assert.match(await page.locator("#next-question").innerText(),/Saved state was refused and reset/,"Tampered approval refused on reload");
    assert.match(await page.locator("#step-label").innerText(),/0 \/ 12/);
    assert.equal(await page.locator("#export").isDisabled(),true,"Rejected data cannot be exported");
    await page.locator("#run-one").click();
    await page.locator("#run-four").click();
    assert.equal(await page.locator("#run-four").getAttribute("aria-pressed"),"true","Ranking expansion is visible and inert");
    assert.match(await page.locator("#step-label").innerText(),/1 \/ 12/,"Ranking controls do not execute extra experiments");
    await page.locator("#candidate-choice").selectOption("14:6");
    await page.locator("#run-one").click();
    assert.match(await page.locator("#next-question").innerText(),/requires an explanatory note/,"Human redirection requires scientific reason");
    assert.match(await page.locator("#step-label").innerText(),/1 \/ 12/,"Rejected redirect does not mutate evidence");
    await page.locator("#review-note").fill("Test the preceding cycle to challenge the local sharpness transfer.");
    await page.locator("#run-one").click();
    assert.match(await page.locator("#step-label").innerText(),/2 \/ 12/);
    assert.match(await page.locator("#history").innerText(),/HUMAN_REDIRECTION/,"Choice provenance visible");
    assert.match(await page.locator("#history").innerText(),/Test the preceding cycle/,"Researcher's exact reasoning retained");
    assert.match(await page.locator("#budget-metrics").innerText(),/HUMAN REDIRECTIONS[\s\S]*1/,"Redirect budget visible");
    await page.reload({waitUntil:"load"});
    assert.match(await page.locator("#history").innerText(),/HUMAN_REDIRECTION/,"Reviewed research persists and replays");
    assert.ok((await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth))<=3,"Living Investigation horizontal overflow at "+width);
  }
  if(width===390 || width===1280){
   // The previous archive visit deliberately selected NULL FIELD. Select
   // NEW MOON explicitly before verifying the shared constellation dusk state.
   await page.goto(origin+"new-moon.html",{waitUntil:"load"});
   await page.goto(origin+"constellation.html",{waitUntil:"load"});
   assert.equal(await page.locator(".co-node").count(),16,"Exactly eleven curated claims and five mechanisms");
   assert.equal(await page.locator("#co-count-claims").innerText(),"11","Claim count sourced from registry");
   assert.equal(await page.locator("#co-count-edges").innerText(),"20","Twenty source-grounded relationships");
   assert.equal(await page.locator(".co-relation").count(),6,"Representative relationships by default");
   assert.equal(await page.locator("body").getAttribute("data-theme"),"dark","Constellation honors the explicitly selected New Moon palette");
   assert.equal(await page.locator(".nf-theme-toggle").count(),1,"A single global appearance control");
   await page.locator(".nf-theme-toggle").click();
   assert.equal(await page.locator("body").getAttribute("data-theme"),"light","Constellation allows explicit rose-paper appearance");
   assert.equal(await page.locator(".nf-theme-toggle").getAttribute("aria-pressed"),"false","Light theme state accessible");
   await page.reload({waitUntil:"load"});
   assert.equal(await page.locator("body").getAttribute("data-theme"),"light","Explicit light preference persists locally");
   await page.locator(".nf-theme-toggle").click();
   assert.equal(await page.locator("body").getAttribute("data-theme"),"dark","Return to dusk appearance");
   await page.locator('[data-co-filter="open-premise"]').click();
   assert.equal(await page.locator(".co-relation").count(),6,"Six open-premise edges retain separate classification");
   assert.equal(await page.locator('[data-co-filter="open-premise"]').getAttribute("aria-pressed"),"true");
   await page.locator('[data-node="phase"]').click();
   assert.match(await page.locator("#co-inspector-scope").innerText(),/span-count/i,"Foundational unproved gate visible");
   assert.equal(await page.locator(".co-relation").count(),1,"Selected node is connected to only its source-linked premise");
   assert.match(await page.locator(".co-relation").first().innerText(),/UNRESOLVED PREMISE/);
   assert.equal(await page.locator('#co-inspector-links a[href="passport.html?claim=phase"]').count(),1,"Canonical Proof Passport deep-link available");
   await page.evaluate(()=>localStorage.setItem("nightfall.journey.v1",JSON.stringify({
    version:1,rootId:"NF-156-184-9",assignmentId:"NF-156-184-9",interest:"proof",notes:{"NF-156-184-9":"Independent local hypothesis"},evidence:{}
   })));
   await page.reload({waitUntil:"load"});
   assert.match(await page.locator("#co-work-tag").innerText(),/LOCAL UNREVIEWED/,"Constellation never promotes browser state");
   assert.match(await page.locator("#co-work-name").innerText(),/Nine marks/);
   await page.locator("#co-work-action").click();
   await page.waitForURL(/join\.html#workspace/);
   assert.match(await page.locator("#join-notes").inputValue(),/Independent local hypothesis/,"Local investigation is resumed intact");
   await page.evaluate(()=>localStorage.removeItem("nightfall.journey.v1"));
   assert.ok((await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth))<=3,"Constellation fits "+width+"px screen");
  }
  assert.deepEqual(faults,[],"Browser failures at "+width+": "+faults.join("; "));
  await page.close();
 }
 console.log("PASS: 3 original-portfolio pages plus Discovery Engine × 3 widths, exact experiment and ZIP export");
}finally{
 await browser?.close();
 await new Promise(resolve=>server.close(resolve));
}
