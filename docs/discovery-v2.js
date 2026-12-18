"use strict";
(() => {
  const input=document.getElementById("dv-search"), clear=document.getElementById("dv-clear"), count=document.getElementById("dv-count");
  if(!input||!clear||!count)return;
  const items=[...document.querySelectorAll("[data-discovery-item]")];
  function render(){
    const terms=input.value.trim().toLocaleLowerCase().split(/\s+/).filter(Boolean);
    let n=0;
    for(const item of items){item.hidden=!terms.every(t=>item.textContent.toLocaleLowerCase().includes(t));if(!item.hidden)n++;}
    count.textContent=n+" of "+items.length+" entries";
  }
  input.addEventListener("input",render);
  clear.addEventListener("click",()=>{input.value="";render();input.focus();});
  input.closest(".dv-filter").hidden=false;render();
})();
