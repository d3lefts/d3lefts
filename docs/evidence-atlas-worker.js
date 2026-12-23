"use strict";
importScripts("evidence-atlas-core.js");
const maxLegacyBytes=64_000_000, manifestLimit=900_000, shardLimit=750_000, maxFullBytes=128_000_000;
const manifestName="proof-receipts-manifest.json";
const origin="https://raw.githubusercontent.com/d3lefts/d3lefts/";
const schema="nightfall.proof-receipt-shards.v1", hex256=/^[0-9a-f]{64}$/;
function ensure(test,message){if(!test)throw Error(message);}
async function fetchBytes(url,cap,signal,missingOK=false){
  const res=await fetch(url,{cache:"no-cache",signal});
  if(missingOK&&res.status===404)return null;
  ensure(res.ok&&res.body,"Receipt file unavailable");
  const rd=res.body.getReader(), pieces=[];
  let size=0;
  try{
    while(true){
      const {value,done}=await rd.read();if(done)break;
      size+=value.byteLength;
      ensure(size<=cap,"Receipt file exceeds browser limit");
      pieces.push(value);
    }
  }catch(e){await rd.cancel().catch(()=>{});throw e;}
  const out=new Uint8Array(size);let i=0;
  for(const p of pieces){out.set(p,i);i+=p.byteLength;}
  return out;
}
const parse=raw=>JSON.parse(new TextDecoder("utf-8",{fatal:true}).decode(raw));
async function readShard(base,kind,r,signal){
  const folder=kind==="records"?"proof-receipt-batches":"proof-receipt-state";
  ensure(r&&hex256.test(r.sha256)&&r.path===folder+"/"+kind+"-"+r.sha256+".json"&&
    Number.isSafeInteger(r.bytes)&&r.bytes>0&&r.bytes<=shardLimit&&Number.isSafeInteger(r.count)&&r.count>0,"Invalid receipt shard reference");
  const raw=await fetchBytes(base+r.path,r.bytes,signal);
  ensure(raw.byteLength===r.bytes,"Receipt shard length mismatch");
  const hash=Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256",raw)),v=>v.toString(16).padStart(2,"0")).join("");
  ensure(hash===r.sha256,"Receipt shard digest mismatch");
  const rows=parse(raw);
  ensure(Array.isArray(rows)&&rows.length===r.count,"Receipt shard count mismatch");
  return rows;
}
async function load(head,full){
  const ref=NFEvidence.sha(head)?head:"proof-receipt-data",base=origin+ref+"/",signal=AbortSignal.timeout(full?95000:48000);
  const manifest=await fetchBytes(base+manifestName,manifestLimit,signal,true);
  if(!manifest){
    const old=parse(await fetchBytes(base+"proof-receipts-live.json",maxLegacyBytes,signal));
    return full?old:NFEvidence.summarize(old);
  }
  const m=parse(manifest), s=m.summary, sh=m.shards;
  ensure(m.schema===schema&&s&&Array.isArray(s.rows)&&s.rows.length<=120&&
    Number.isSafeInteger(s.count)&&s.count>=0&&Number.isSafeInteger(s.unique)&&s.unique>=0&&s.unique<=s.count&&
    Number.isSafeInteger(s.unresolved)&&s.unresolved>=0&&m.last_scan,"Invalid manifest");
  if(!full)return {...s,scan:m.last_scan,sharded:true};
  ensure(sh&&Array.isArray(sh.records)&&Array.isArray(sh.unresolved),"Invalid manifest shard collection");
  const descriptors=sh.records.concat(sh.unresolved);
  ensure(descriptors.length<=2500&&new Set(descriptors.map(r=>r.path)).size===descriptors.length&&
    descriptors.reduce((n,r)=>n+r.bytes,0)<=maxFullBytes,"Full receipt scan exceeds browser limit");
  const data={schema:"nightfall.proof-receipt-index.v1",records:[],unresolved:[],last_scan:m.last_scan};
  for(const kind of ["records","unresolved"]){
    for(let i=0;i<sh[kind].length;i+=4){
      const result=await Promise.all(sh[kind].slice(i,i+4).map(r=>readShard(base,kind,r,signal)));
      for(const rows of result)for(const row of rows)data[kind].push(row);
    }
  }
  ensure(data.records.length===s.count&&data.unresolved.length===s.unresolved,"Reconstructed counts differ from manifest");
  return data;
}
self.onmessage=async event=>{
  try{self.postMessage({ok:true,data:await load(event.data?.head,event.data?.full===true)});}
  catch{self.postMessage({ok:false});}
};
