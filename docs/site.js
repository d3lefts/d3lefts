"use strict";
/* NIGHTFALL shared chrome only.
 * Scientific metadata lives in research-registry.js, and the 33-document
 * library owns its filter renderer. No shadow catalogues in global chrome. */
(() => {
 const menu=document.getElementById("menu-button");
 const nav=document.getElementById("site-nav");
 if(menu&&nav){
  const closeMenu=()=>{
   nav.classList.remove("open");
   menu.setAttribute("aria-expanded","false");
   menu.textContent="MENU +";
  };
  menu.addEventListener("click",()=>{
   const open=nav.classList.toggle("open");
   menu.setAttribute("aria-expanded",String(open));
   menu.textContent=open?"CLOSE −":"MENU +";
  });
  nav.querySelectorAll("a").forEach(a=>a.addEventListener("click",closeMenu));
  document.addEventListener("keydown",e=>{
   if(e.key==="Escape"&&nav.classList.contains("open")){closeMenu();menu.focus();}
  });
  document.addEventListener("click",e=>{
   if(nav.classList.contains("open")&&!nav.contains(e.target)&&!menu.contains(e.target))closeMenu();
  });
 }

 const main=document.querySelector("main");
 const page=location.pathname.split("/").pop()||"index.html";
 // The Commonwealth civic family has a separate identity and its own navigation.
 // Keep the basic mobile menu above, but do not inject NIGHTFALL research routes.
 if(page==="commonwealth.html"||page.startsWith("commonwealth-"))return;
 // The two entrances are distinct documents: NULL FIELD is active, NEW MOON is archival. Source pages remain shared,
 // but offer both destination routes independently of the reading palette.
 const header=document.querySelector(".header");
 if(header&&main&&page!=="index.html"&&page!=="new-moon.html"&&!document.querySelector(".nf-home-route-nav")){
  const routes=document.createElement("nav");
  routes.className="nf-home-route-nav nf-global-route-nav wrap";
  routes.setAttribute("aria-label","Choose NIGHTFALL experience");
  routes.innerHTML='<span class="nf-route-caption">TWO ENTRANCES / SHARED RESEARCH RECORD</span>'+
   '<a href="index.html" data-nf-route="archive"><span>01</span> NULL FIELD <small>Active research</small></a>'+
   '<a href="new-moon.html" data-nf-route="moon"><span>02</span> NEW MOON <small>Archived research</small></a>';
  header.insertAdjacentElement("afterend",routes);
 }

 // Static top-level navigation is complete without JavaScript; app-owned
 // workbenches own their own chrome. Do not inject duplicate journeys.
 if(!main||["index.html","new-moon.html","constellation.html","review.html"].includes(page)||page==="research-overview.html"||page==="optimization-frontier.html"||page==="discovery-journal.html"||
    document.querySelector("#app")||document.querySelector(".app")||main.closest(".app"))return;

 // Single source for the specialist-page route taxonomy. A destination means
 // where a task belongs, never that it is mathematically complete.
 // Research source pages are shared. Named active and historical pages use
 // their editorial lifecycle regardless of the reader-selected palette.
 const preferredMoon=()=>{
  try{
   const v=localStorage.getItem("nightfall.theme.v1");
   if(v==="dusk"||v==="light")return v==="dusk";
  }catch(_){}
  return document.documentElement?.getAttribute?.("data-nf-theme")==="dusk";
 };
 // Canonical page ownership is independent of a reader's color palette.
 // The "archive" token in data-nf-route remains a legacy LIGHT palette ID.
 const activePages=new Set(["november-2026.html","product-space-influence.html","observability.html","active-proof-passport.html","kaczmarz-proof-passport.html","four-shuffle-proof-passport.html","finite-product-influence-proof-passport.html","cubic-obstruction-proof-passport.html","nested-address-proof-passport.html","finite-palette-recovery-proof-passport.html","fair-sign-cubic-proof-passport.html","universal-spectral-proof-passport.html","certificate-acquisition-proof-passport.html","phase-block-proof-passport.html","phase-adaptive-branch-proof-passport.html","lean-certificate-provenance.html","frontier.html","desk.html","discovery.html","orchestrator.html","agenda.html"]);
 const historicalPages=new Set(["erdos-paper.html","living-paper.html","findings-20261029.html","sidon-arity.html"]);
 const homeDestination={id:"home",label:"",href:""};
 const updateHome=(moon)=>{
  const historical=historicalPages.has(page)?true:activePages.has(page)?false:moon;
  homeDestination.href=historical?"new-moon.html#archived-records":"index.html#flagships";
  homeDestination.label=historical?"01 / NEW MOON · Archived research":"01 / NULL FIELD · Active research";
 };
 updateHome(preferredMoon());
 const destinations=[
  homeDestination,
  {id:"constellation",label:"02 / Constellation · Connections",href:"constellation.html#map"},
  {id:"review",label:"03 / Independent Review · Challenge",href:"review.html#priority"}
 ];
 const routes={
  "research.html":"home","living-paper.html":"home","erdos-paper.html":"home",
  "observability.html":"home","november-2026.html":"home","product-space-influence.html":"home","active-proof-passport.html":"home","kaczmarz-proof-passport.html":"home","four-shuffle-proof-passport.html":"home","finite-product-influence-proof-passport.html":"home","cubic-obstruction-proof-passport.html":"home","nested-address-proof-passport.html":"home","finite-palette-recovery-proof-passport.html":"home","fair-sign-cubic-proof-passport.html":"home","universal-spectral-proof-passport.html":"home","certificate-acquisition-proof-passport.html":"home","phase-block-proof-passport.html":"home","phase-adaptive-branch-proof-passport.html":"home","lean-certificate-provenance.html":"home","sidon-arity.html":"home",
  "findings-20261029.html":"home","agenda.html":"home","about.html":"home",
  "atlas.html":"constellation","join.html":"constellation",
  "frontier.html":"constellation","discovery.html":"constellation","orchestrator.html":"constellation",
  "claim-lab.html":"constellation","exact-research.html":"constellation","living-investigation.html":"constellation",
  "referee.html":"review","adversary.html":"review","evidence.html":"review",
  "evidence-practice.html":"review","passport.html":"review","judgment-provenance.html":"review"
 };
 const createLink=(href,label)=>{
  const a=document.createElement("a");a.href=href;a.textContent=label;return a;
 };
 // The journey rail is an optional specialist-only return path. It reads
 // whitelisted state; unknown IDs, malformed JSON and untrusted HTML never
 // control link destinations. Join hosts the origin workflow, so only its
 // three-destination breadcrumb is needed.
 let rail=document.querySelector(".nf-journey-rail");
 if(page!=="join.html"&&!rail){
  let title="";
  try{
   const state=JSON.parse(localStorage.getItem("nightfall.journey.v1")||"null");
   const names={"NF-156-184-9":"Maximal Sidon boundary","NF-Q7-R6":"Q7 graph boundary"};
   if(state&&state.version===1&&Object.prototype.hasOwnProperty.call(names,state.rootId))title=names[state.rootId];
  }catch(_){}
  let claimReturn=null;
  try{
   const last=JSON.parse(localStorage.getItem("nightfall.claim.journey.v1")||"null");
   const labels={sidon30:"30-point Sidon",erdos36:"Erdős overlap",phase:"Phase retrieval",adaptive:"Adaptive decoder",werner:"Werner states",pas:"Proof After Scarcity"};
   const target=last?.selected;
   if(last?.version===1&&Object.prototype.hasOwnProperty.call(labels,target?.claimId)&&
      Number.isSafeInteger(target.index)&&target.index>=0&&target.index<20){
    claimReturn={title:labels[target.claimId],url:"join.html?claim="+encodeURIComponent(target.claimId)+"&obligation="+target.index+"#claim-investigation"};
   }
  }catch(_){}
  if(!document.querySelector('link[data-nf-rail-style]')){
   const sheet=document.createElement("link");
   sheet.rel="stylesheet";sheet.href="journey-rail.css";
   sheet.dataset.nfRailStyle="";document.head.append(sheet);
  }
  rail=document.createElement("nav");
  rail.className="nf-journey-rail";
  rail.setAttribute("aria-label","Guided research navigation");
  const tag=document.createElement("span");tag.textContent=claimReturn?"RESUME THIS CLAIM":title?"RESUME RESEARCH":"ONE GUIDED PATH";
  const primary=createLink(claimReturn?claimReturn.url:title?"join.html#workspace":"join.html#results",
   claimReturn?"Return to "+claimReturn.title+" / exact obligation ↗":title?"Return to "+title+" ↗":"Results → process → open problem ↗");
  const gap=document.createElement("span");gap.className="nf-rail-spacer";
  rail.append(tag,primary,gap,createLink("constellation.html","Constellation"),
   createLink("join.html#method","The process"),createLink("join.html#assignment","Find a problem"));
  main.before(rail);
 }
 if(document.querySelector(".nf-process-thread"))return;
 const thread=document.createElement("nav");
 thread.className="nf-process-thread";
 thread.setAttribute("aria-label","Three NIGHTFALL destinations: results, connected mechanisms, independent challenge");
 const inferred=routes[page]||"constellation";
 for(const destination of destinations){
  const a=createLink(destination.href,destination.label);
  if(destination.id===inferred)a.setAttribute("aria-current","page");
  thread.append(a);
 }
 // The palette button still changes the atmosphere on specialist pages.
 // Its corresponding homepage handoff stays synchronized without a reload.
 if(typeof window!=="undefined"&&typeof window.addEventListener==="function"){
  window.addEventListener("nightfall-theme-change",()=>{
   updateHome(document.documentElement?.getAttribute?.("data-nf-theme")==="dusk");
   const a=thread.querySelector?.("a");
   if(a){a.href=homeDestination.href;a.textContent=homeDestination.label;}
  });
 }
 if(page==="join.html"){
  const hero=main.querySelector(".join-hero");
  if(hero)hero.insertAdjacentElement("afterend",thread);
  else main.prepend(thread);
 }else if(rail)rail.insertAdjacentElement("afterend",thread);
 else main.before(thread);
})();
