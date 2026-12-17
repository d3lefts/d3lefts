"use strict";
importScripts("evidence-atlas-core.js");
const maxBytes=64_000_000;
const origin="https://raw.githubusercontent.com/d3lefts/d3lefts/";
async function load(head){
  const ref=NFEvidence.sha(head)?head:"proof-receipt-data";
  const response=await fetch(origin+ref+"/proof-receipts-live.json",{cache:"no-cache",signal:AbortSignal.timeout(50000)});
  if(!response.ok||!response.body)throw Error("Receipt index unavailable");
  const rd=response.body.getReader(), decoder=new TextDecoder("utf-8",{fatal:true}), parts=[];
  let size=0;
  try{
    while(true){
      const {value,done}=await rd.read(); if(done)break;
      size+=value.byteLength;
      if(size>maxBytes)throw Error("Receipt index exceeds browser limit");
      parts.push(decoder.decode(value,{stream:true}));
    }
  }catch(e){await rd.cancel().catch(()=>{});throw e;}
  parts.push(decoder.decode());
  return NFEvidence.summarize(JSON.parse(parts.join("")));
}
self.onmessage=async event=>{
  try{self.postMessage({ok:true,data:await load(event.data?.head)});}
  catch{self.postMessage({ok:false});}
};
