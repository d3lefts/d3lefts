"use strict";
document.addEventListener("DOMContentLoaded",async()=>{
  const $=id=>document.getElementById(id),repo="https://github.com/d3lefts/d3lefts";
  const node=(tag,text,klass)=>{const el=document.createElement(tag);if(text!==undefined)el.textContent=text;if(klass)el.className=klass;return el;};
  const link=(label,url)=>{const a=node("a",label);a.href=url;return a;};
  const sha=s=>typeof s==="string"&&/^[a-f0-9]{40}$/.test(s);
  const number=n=>Number.isSafeInteger(n)&&n>0;
  const source=(path,head,line)=>repo+"/blob/"+head+"/"+path.split("/").map(encodeURIComponent).join("/")+(number(line)?"#L"+line:"");
  const safePath=p=>typeof p==="string"&&!p.split("/").includes("..")&&!p.startsWith("/");
  async function get(url,schema){const r=await fetch(url,{cache:"no-cache"});if(!r.ok)throw Error("HTTP "+r.status);const d=await r.json();if(d.schema!==schema)throw Error("Unexpected schema");return d;}
  function fetchIndex(full){
    return new Promise((resolve,reject)=>{
      const worker=new Worker("evidence-atlas-worker.js");
      const finish=(cb,value)=>{clearTimeout(timer);worker.terminate();cb(value);};
      const timer=setTimeout(()=>finish(reject,Error("Receipt index timed out")),full?100000:53000);
      worker.onmessage=e=>e.data?.ok?finish(resolve,e.data.data):finish(reject,Error("Receipt feed unavailable"));
      worker.onerror=()=>finish(reject,Error("Receipt feed unavailable"));
      worker.postMessage({full});
    });
  }
  const [historical,live]=await Promise.allSettled([get("proof-passport-v3.json","nightfall.generated-proof-passports.v3"),fetchIndex(false)]);
  const h=historical.status==="fulfilled"?historical.value:null,l=live.status==="fulfilled"?live.value:null;
  const legacy=(h?.records||[]).map(r=>({...r,layer:"legacy",label:r.title||r.original_id||r.id}));
  let rows=[];
  function setRows(records,unresolved=[]){
    rows=[...records].sort((a,b)=>b.run-a.run||b.job-a.job).map(r=>({...r,layer:"live",label:r.declaration,state:r.kind})).concat(legacy,
      unresolved.map(r=>({...r,layer:"unresolved",label:r.workflow,state:"Unresolved — not a named receipt"})));
  }
  setRows(l?.rows||[]);
  $("receipt-status").textContent=l?"Showing recent named receipts. Load the full index to search every published batch and unresolved lead.":"Live feed unavailable; showing the frozen archive only.";
  $("receipt-summary").textContent=(l?.count||0)+" published named observations · "+legacy.length+" historical references · "+(l?.unresolved||0)+" unresolved leads"+(l?.scan?.utc?" · Last published scan "+l.scan.utc:"")+(l?.scan?.budget_exhausted?" · Scan partial (job budget reached)":"");
  $("receipt-load-full").addEventListener("click",async()=>{
    $("receipt-load-full").disabled=true;
    $("receipt-status").textContent="Loading and checking the full receipt index…";
    try{
      const data=await fetchIndex(true);
      setRows(data.records,data.unresolved);
      $("receipt-status").textContent="Full published index loaded. Named receipts, historical references and unresolved leads retain their original scopes.";
      limit=30;render();$("receipt-load-full").hidden=true;
    }catch{
      $("receipt-status").textContent="Full index unavailable or above the browser limit. Recent receipts and the archive remain available.";
      $("receipt-load-full").disabled=false;
    }
  });
  let limit=30;
  function render(){
    const q=$("receipt-search").value.toLowerCase().trim(),mode=$("receipt-mode").value;
    const matches=rows.filter(r=>(mode==="all"?r.layer!=="unresolved":r.layer===mode)&&(!q||JSON.stringify(r).toLowerCase().includes(q)));
    $("receipt-count").textContent=matches.length+" matching references; showing "+Math.min(limit,matches.length)+".";
    $("receipt-results").replaceChildren();
    for(const r of matches.slice(0,limit)){
      const a=node("article");a.append(node("h3",r.label),node("p",(r.layer==="live"?"Observed named CI audit":r.layer==="legacy"?"Frozen historical reference":"Unresolved lead")+" · "+(r.state||""),"nf-pub-meta"));
      if(r.scope||r.reason)a.append(node("p",r.scope||r.reason));
      if(r.declarations?.length)a.append(node("p",r.declarations.join(" · "),"nf-pub-meta"));
      if(r.path)a.append(node("p",r.path,"nf-pub-meta"));
      if(r.blob)a.append(node("p","Source blob "+r.blob+(r.source_match?" · "+r.source_match:""),"nf-pub-meta"));
      if(r.axioms)a.append(node("p","Reported axioms: "+(r.axioms.join(", ")||"none"),"nf-pub-meta"));
      if(r.gate_steps)a.append(node("p","Successful job steps: "+r.gate_steps.join(" · "),"nf-pub-meta"));
      const links=node("div",undefined,"nf-pub-links");
      if(number(r.run))links.append(link("Original run "+r.run+" ↗",repo+"/actions/runs/"+r.run));
      if(number(r.run)&&number(r.job))links.append(link("Original job ↗",repo+"/actions/runs/"+r.run+"/job/"+r.job));
      if(sha(r.head))links.append(link("Exact checkout commit ↗",repo+"/commit/"+r.head));
      if(number(r.run)&&number(r.artifact?.id))links.append(link("Original receipt artifact ↗",repo+"/actions/runs/"+r.run+"/artifacts/"+r.artifact.id));
      if(r.artifact?.sha256)a.append(node("p","Artifact SHA-256 "+r.artifact.sha256,"nf-pub-meta"));
      if(safePath(r.path)&&sha(r.head))links.append(link(number(r.line)?"Declaration source (line "+r.line+") ↗":"Source at recorded commit ↗",source(r.path,r.head,r.line)));
      if(safePath(r.origin))links.append(link("Original historical ledger ↗",source(r.origin,"main")));
      a.append(links);$("receipt-results").append(a);
    }
    $("receipt-more").hidden=matches.length<=limit;
  }
  for(const id of ["receipt-search","receipt-mode"])$(id).addEventListener("input",()=>{limit=30;render();});
  $("receipt-more").addEventListener("click",()=>{limit+=30;render();});render();
});
