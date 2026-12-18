"use strict";
(()=>{
 const root=document.getElementById("pathways");
 if(!root)return;
 const $=id=>document.getElementById(id);
 const search=$("mp-search"), relation=$("mp-relation"), count=$("mp-count");
 const cards=[...root.querySelectorAll("[data-path-card]")];
 function render(){
  const terms=search.value.trim().toLocaleLowerCase().split(/\s+/).filter(Boolean), type=relation.value;
  let n=0,edges=0;
  for(const card of cards){
   let hits=0;
   const title=card.querySelector("summary").textContent.toLocaleLowerCase();
   for(const edge of card.querySelectorAll("[data-path-edge]")){
    edge.hidden=(type!=="all"&&edge.dataset.relation!==type)||!terms.every(t=>(title+" "+edge.textContent.toLocaleLowerCase()).includes(t));
    if(!edge.hidden)hits++;
   }
   card.hidden=hits===0;
   if(hits){n++;edges+=hits;}
   if(terms.length||type!=="all")card.open=hits>0;
  }
  for(const group of root.querySelectorAll(".mp-group")){
   if(!group.querySelector("[data-path-card]"))continue;
   group.hidden=![...group.querySelectorAll("[data-path-card]")].some(c=>!c.hidden);
  }
  count.textContent=n+" of "+cards.length+" pathways · "+edges+" matching relationships or notes";
 }
 function openAnchor(){
  const target=document.getElementById(location.hash.slice(1));
  if(target?.hidden){search.value="";relation.value="all";render();}
  if(target?.matches(".mp-passport,.mp-card")){target.open=true;}
 }
 search.addEventListener("input",render);
 relation.addEventListener("change",render);
 $("mp-reset").addEventListener("click",()=>{search.value="";relation.value="all";for(const card of cards)card.open=false;render();search.focus();});
 window.addEventListener("hashchange",openAnchor);
 root.addEventListener("click",e=>{const a=e.target.closest("a[href^='#']");if(a){const t=document.getElementById(a.getAttribute("href").slice(1));if(t?.hidden){search.value="";relation.value="all";render();}if(t?.matches("details"))t.open=true;}});
 $("mp-controls").hidden=false;
 render();openAnchor();
})();
