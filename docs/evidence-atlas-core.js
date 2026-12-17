/* Shared, side-effect free normalization for the page and its receipt worker. */
(function(root,factory){
  const api=factory();
  if(typeof module==="object"&&module.exports)module.exports=api;else root.NFEvidence=api;
})(globalThis,()=>{
  "use strict";
  const repo="https://github.com/d3lefts/d3lefts";
  const sha=s=>typeof s==="string"&&/^[0-9a-f]{40}$/.test(s);
  const id=n=>Number.isSafeInteger(n)&&n>0;
  const dec=s=>typeof s==="string"&&/^[A-Za-z_][A-Za-z0-9_'.]*$/.test(s);
  const finitePath=p=>typeof p==="string"&&p.startsWith("research/")&&p.endsWith(".lean")&&
    p.split("/").every(s=>s&&s!=="."&&s!==".."&&!/\\/.test(s));
  const evidenceUrl=s=>{
    if(typeof s!=="string"||!s.startsWith("https://"))return "";
    try{const u=new URL(s);return u.protocol==="https:"&&!u.username&&!u.password?u.href:"";}catch{return "";}
  };
  const blob=(p,h,line)=>finitePath(p)&&sha(h)?repo+"/blob/"+h+"/"+p.split("/").map(encodeURIComponent).join("/")+(id(line)?"#L"+line:""):"";
  const run=(r,j)=>id(r)?repo+"/actions/runs/"+r+(id(j)?"/job/"+j:""):"";
  const t=s=>typeof s==="string"?s:"";
  function summarize(feed){
    if(feed?.schema!=="nightfall.proof-receipt-index.v1"||!Array.isArray(feed.records))throw Error("Unexpected receipt index");
    const latest=new Map(), valid=r=>r&&id(r.run)&&id(r.job)&&sha(r.blob)&&sha(r.head)&&dec(r.declaration)&&finitePath(r.path);
    const cmp=(a,b)=>a.run-b.run||a.job-b.job||(a.attempt||0)-(b.attempt||0);
    let invalid=0;
    for(const row of feed.records){
      if(!valid(row)){invalid++;continue;}
      const key=row.blob+"|"+row.declaration, old=latest.get(key);
      if(!old||cmp(row,old)>0)latest.set(key,row);
    }
    return {count:feed.records.length-invalid,unique:latest.size,invalid,
      unresolved:Array.isArray(feed.unresolved)?feed.unresolved.length:0,
      scan:feed.last_scan||{},rows:[...latest.values()].sort((a,b)=>cmp(b,a)||a.declaration.localeCompare(b.declaration)).slice(0,120)};
  }
  function receiptRow(r){
    const url=blob(r.path,r.head,r.line);
    if(!url||!id(r.run)||!id(r.job)||!dec(r.declaration)||!sha(r.blob))return null;
    return {id:r.blob.slice(0,12),title:r.declaration,claim:r.path,group:"named",
      kernel:t(r.kind)||"Observed named audit",manuscript:"Not inferred",review:"Not inferred",
      evidence:t(r.workflow)+" · run "+r.run+(r.date?" · "+r.date:""),
      limit:Array.isArray(r.axioms)?"Reported axioms: "+(r.axioms.join(", ")||"none"):"",
      source:url,receipt:run(r.run,r.job),blob:r.blob};
  }
  function researchRows(seed,recent,catalogue){
    const results=new Map(seed.filter(r=>r?.id&&r.title).map(r=>[r.id,r]));
    const canonicalIds={
      "q2-c105":"Q2-FINITE","q2-infinite-hoeffding":"Q2-INFINITE",
      "aa-printed-cube":"REC-aa-all-product",
      "NF-PS-Q2-FINITE-C105-20261117":"Q2-FINITE",
      "NF-BOUVEL-SHUFFLE45-20261111":"SHUFFLE-45"
    };
    const applyJournal=r=>{
      if(!r?.id||!r.title)return;
      const key=canonicalIds[r.id]||"REC-"+r.id;
      if(r.id==="aa-printed-cube"&&results.has(key))return;
      const existing=results.get(key);
      if(existing){
        // The curated coverage and review are tied to a frozen scope. Link newer log entries
        // separately instead of silently overwriting the evidence interpretation.
        results.set(key,{...existing,log:r.source,logNote:r.status_label||r.tier||""});
      }else{
        results.set(key,{id:key,title:r.title,claim:r.claim||r.scope,group:"journal",
          kernel:r.status_label||r.tier||"Status not supplied",manuscript:"Not stated",review:"Not stated",
          limit:r.limit||r.scope,source:r.source,receipt:r.receipt||run(r.run),logNote:r.certificate});
      }
    };
    (Array.isArray(recent)?recent:[]).forEach(applyJournal);
    for(const c of Array.isArray(catalogue)?catalogue:[]){
      if(!c?.id||!c.title)continue;
      const key=canonicalIds[c.id]||c.id;
      if(results.has(key))continue;
      const formal=c.formal||{};
      results.set(key,{id:key,title:c.title,claim:t(c.claim_scope)||t(c.claim),group:"catalogue",
        kernel:c.validity||"Status not supplied",manuscript:"Not stated",review:c.review||"Not stated",
        limit:Array.isArray(c.open_gates)?c.open_gates.join(" · "):t(c.open_gates),source:repo+"/blob/main/research/catalogue/CLAIMS.json",
        receipt:evidenceUrl(formal.receipt)||run(formal.run)});
    }
    return [...results.values()];
  }
  function csv(rows){
    const cell=s=>{
      s=String(s??"");
      if(/^[\s]*[=+\-@\t\r\n]/.test(s))s="'"+s;
      return '"'+s.replace(/"/g,'""')+'"';
    };
    const fields=["id","title","claim","kernel","manuscript","review","limit","venue","kind","evidence","blob","source","receipt","reviewUrl","log","logNote"];
    return [fields.join(","),...rows.map(x=>fields.map(k=>cell(x[k])).join(","))].join("\r\n")+"\r\n";
  }
  return {repo,sha,blob,run,evidenceUrl,summarize,receiptRow,researchRows,csv};
});
