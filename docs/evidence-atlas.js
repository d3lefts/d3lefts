"use strict";
(async()=>{
  const N=globalThis.NFEvidence, $=id=>document.getElementById("ea-"+id);
  if(!N||!$("results"))return;
  const num=n=>Intl.NumberFormat().format(n);
  const stamp=s=>{const d=new Date(s);return s&&!Number.isNaN(+d)?d.toISOString().slice(0,16).replace("T"," ")+" UTC":"";};
  const make=(tag,txt,cls)=>{const n=document.createElement(tag);if(txt!==undefined)n.textContent=txt;if(cls)n.className=cls;return n;};
  const appendLink=(container,label,url)=>{const u=N.evidenceUrl(url);if(u){const a=make("a",label);a.href=u;container.append(a);}};
  const limits={results:[["all","All result entries"],["curated","Curated inventory"],["journal","Research register"],["catalogue","Claim catalogue"]],
    receipts:[["all","All recent endpoints"],["artifact","Artifact-backed entries"],["job","Named audit entries"]],
    reviews:[["all","All review and scoring records"],["Cairn Commons","Cairn Commons"],["EinsteinArena","EinsteinArena"]]};
  const cacheKey="nightfall:evidence-atlas:receipt:v1";
  const cache=()=>{try{return JSON.parse(sessionStorage.getItem(cacheKey)||"null");}catch{return null;}};
  function save(data,head){try{sessionStorage.setItem(cacheKey,JSON.stringify({data,head,when:Date.now()}));}catch{/* site still works */}}
  async function get(url){const res=await fetch(url,{cache:"no-cache",signal:AbortSignal.timeout(12000)});if(!res.ok)throw Error("Source unavailable");return res.json();}
  let seed,recent,catalogue=[],evidence,results=[],view="results",visible=24,selection=[],running=false;
  let currentHead="", lastNoHeadDownload=0, workerActive;
  const researchUrl="https://raw.githubusercontent.com/d3lefts/d3lefts/main/research/catalogue/CLAIMS.json";
  async function getSeed(){
    try{const d=await get("evidence-atlas-data.json");if(d?.schema!=="nightfall.evidence-atlas.v1"||!Array.isArray(d.results)||!Array.isArray(d.reviews))throw Error("Schema");return d;}
    catch{return null;}
  }
  function fact(dl,key,value){if(!value)return;const row=make("div");row.append(make("dt",key),make("dd",value));dl.append(row);}
  function classify(r,key){
    if(key==="all")return true;
    if(view==="results")return r.group===key;
    if(view==="reviews")return r.venue===key;
    return key==="artifact"?/artifact/i.test(r.kernel):!/artifact/i.test(r.kernel);
  }
  function row(r){
    const article=make("article",undefined,"ea-row");
    const main=make("div"), side=make("div"), dl=make("dl");
    const meta=view==="reviews"?r.venue+" / "+r.id:view==="receipts"?"Lean endpoint / "+r.id:r.id+" / "+({curated:"Curated inventory",journal:"Research register",catalogue:"Claim catalogue"}[r.group]||"Research");
    main.append(make("p",meta,"ea-signal"),make("h2",r.title),make("p",r.claim||""));
    const links=make("div",undefined,"nf-pub-links");
    appendLink(links,view==="receipts"?"Exact source ↗":"Primary source ↗",r.source);
    appendLink(links,view==="receipts"?"Audit job ↗":view==="reviews"?"Related source ↗":"Kernel / evidence ↗",r.receipt);
    appendLink(links,"Outside evidence ↗",r.reviewUrl);
    if(r.log&&r.log!==r.source)appendLink(links,"Research log ↗",r.log);
    if(links.childElementCount)main.append(links);
    if(view==="results"){fact(dl,"Kernel evidence",r.kernel);fact(dl,"Manuscript coverage",r.manuscript);fact(dl,"Outside review",r.review);}
    if(view==="receipts"){fact(dl,"Observed evidence",r.kernel);fact(dl,"Run",r.evidence);fact(dl,"Source blob",r.blob);}
    if(view==="reviews"){fact(dl,"Review type",r.kind);fact(dl,"Reviewer / method",r.review);}
    fact(dl,"Scope boundary",r.limit);
    side.append(dl);article.append(main,side);return article;
  }
  function render(){
    const list=view==="results"?results:view==="reviews"?(seed?.reviews||[]):(evidence?.rows||[]).map(N.receiptRow).filter(Boolean);
    const terms=$("search").value.trim().toLocaleLowerCase().split(/\s+/).filter(Boolean), filter=$("filter").value;
    selection=list.filter(r=>classify(r,filter)&&terms.every(term=>Object.values(r).join(" ").toLocaleLowerCase().includes(term)));
    $("count").textContent=num(selection.length)+" matching "+(view==="receipts"?"recent named endpoints":"entries")+" · "+num(Math.min(visible,selection.length))+" shown.";
    const items=selection.slice(0,visible).map(row);
    $("results").replaceChildren(...(items.length?items:[make("p","No entries match these filters.")]));
    $("more").hidden=selection.length<=visible;
    $("export").disabled=selection.length===0;
    $("result-total").textContent=results.length?num(results.length):"—";
    $("endpoint-total").textContent=evidence?num(evidence.unique):"—";
    const reviewed=seed?.publishing?.reviewedCairnClaims;
    $("review-total").textContent=Array.isArray(reviewed)?num(new Set(reviewed).size):"—";
  }
  function select(next){
    view=next;visible=24;
    document.querySelectorAll("[data-view]").forEach(b=>b.setAttribute("aria-pressed",String(b.dataset.view===view)));
    $("filter").replaceChildren(...limits[view].map(([v,label])=>{const o=make("option",label);o.value=v;return o;}));
    $("search").placeholder={results:"Try Shuffle or GSP",receipts:"Try an endpoint name or run ID",reviews:"Try C-74 or Sidon"}[next];
    render();
  }
  function leanText(prefix){
    if(!evidence){$("lean-state").textContent=prefix;return;}
    const d=stamp(evidence.scan?.utc);
    $("lean-state").textContent=prefix+(d?" · last published scan "+d:"")+
      " · "+num(evidence.count)+" receipt entries"+
      (evidence.scan?.budget_exhausted?" · partial scan (job budget reached)":"")+
      (evidence.unresolved?" · "+num(evidence.unresolved)+" unresolved":"")+
      (evidence.invalid?" · "+num(evidence.invalid)+" records rejected":"");
  }
  async function loadWorker(head){
    return new Promise((resolve,reject)=>{
      try{const w=new Worker("evidence-atlas-worker.js");workerActive=w;
        const done=(cb,value)=>{clearTimeout(timer);w.terminate();if(workerActive===w)workerActive=null;cb(value);};
        const timer=setTimeout(()=>done(reject,Error("Timeout")),55000);
        w.onmessage=e=>e.data?.ok?done(resolve,e.data.data):done(reject,Error("Index unavailable"));
        w.onerror=()=>done(reject,Error("Index unavailable"));
        w.postMessage({head});
      }catch(e){reject(e);}
    });
  }
  async function freshReceipts(manual){
    let head="";
    try{const d=await get("https://api.github.com/repos/d3lefts/d3lefts/git/ref/heads/proof-receipt-data");if(N.sha(d.object?.sha))head=d.object.sha;}catch{/* raw branch fallback */}
    if(head&&head===currentHead&&evidence){leanText("Published Lean receipt feed");return;}
    if(!head&&!manual&&Date.now()-lastNoHeadDownload<3600000)return;
    if(!head)lastNoHeadDownload=Date.now();
    try{
      const incoming=await loadWorker(head);
      if(evidence&&incoming.scan?.utc&&Date.parse(incoming.scan.utc)<Date.parse(evidence.scan?.utc)){
        leanText("Older response ignored; keeping the newer snapshot");return;
      }
      evidence=incoming;currentHead=head;save(evidence,head);leanText("Published Lean receipt feed");render();
    }catch{leanText(evidence?"Live Lean feed unavailable; showing saved data":"Lean feed unavailable; use the full receipt index.");}
  }
  async function refresh(manual=false){
    if(running)return;running=true;$("refresh").disabled=true;
    const research=Promise.allSettled([get("recent-research.json"),get(researchUrl)]).then(([journal,cat])=>{
      const gotJournal=journal.status==="fulfilled"&&journal.value?.schema==="nightfall.recent-research-passports.v1"&&Array.isArray(journal.value.claims);
      const gotCatalogue=cat.status==="fulfilled"&&cat.value?.schema_version==="1.0"&&Array.isArray(cat.value.claims);
      if(gotJournal)recent=journal.value.claims;
      if(gotCatalogue)catalogue=cat.value.claims;
      $("result-state").textContent=(gotJournal?"Research register: loaded":"Research register: last saved snapshot")+
        " · "+(gotCatalogue?"claim catalogue: loaded":"claim catalogue: not refreshed");
      results=N.researchRows(seed?.results||[],recent,catalogue);render();
    });
    try{await Promise.allSettled([research,freshReceipts(manual)]);}finally{running=false;$("refresh").disabled=false;}
  }
  seed=await getSeed();recent=seed?.recentFallback||[];
  const stored=cache();
  if(stored?.data?.rows&&(!seed||Date.parse(stored.data.scan?.utc)>=Date.parse(seed.receiptSnapshot?.scan?.utc))){
    evidence=stored.data;currentHead=N.sha(stored.head)?stored.head:"";if(!currentHead)lastNoHeadDownload=stored.when||0;
  }else evidence=seed?.receiptSnapshot||null;
  results=N.researchRows(seed?.results||[],recent,catalogue);
  if(!seed)$("result-state").textContent="Curated snapshot unavailable; checking public registers.";
  leanText(evidence?"Saved Lean snapshot; checking for updates":"Checking the published Lean receipt feed…");
  document.querySelectorAll("[data-view]").forEach(b=>b.addEventListener("click",()=>select(b.dataset.view)));
  for(const key of ["search","filter"])$(key).addEventListener("input",()=>{visible=24;render();});
  $("more").addEventListener("click",()=>{visible+=24;render();});
  $("refresh").addEventListener("click",()=>refresh(true));
  $("export").addEventListener("click",()=>{
    const url=URL.createObjectURL(new Blob(["\ufeff"+N.csv(selection)],{type:"text/csv;charset=utf-8"}));
    const a=make("a");a.href=url;a.download="nightfall-evidence-"+view+".csv";document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),1500);
  });
  window.addEventListener("pagehide",()=>workerActive?.terminate());
  const interval=15*60*1000;let lastCheck=Date.now();
  const periodic=()=>{if(!document.hidden&&Date.now()-lastCheck>=interval){lastCheck=Date.now();refresh();}};
  document.addEventListener("visibilitychange",periodic);setInterval(periodic,interval);
  select("results");refresh();
})();
