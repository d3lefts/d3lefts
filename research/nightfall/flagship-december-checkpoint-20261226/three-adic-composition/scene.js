'use strict';
const $=id=>document.getElementById(id), cv=$('cube'), ct=cv.getContext('2d');
let program=Lab.presets[0].slice(), n=1, view='all', yaw=.63, pitch=.49, scale=1, orbit=false, selected='120',hover='',hit=[],timer=null,drag=null,W,H,D,redraw=true;
const colors=['#5ad6be','#78bafb','#a69aee'],gold='#ffc16a';
const labels=['Idle','First port','Second port'];
function set(id,x){$(id).textContent=x}
function legend(){
 const rows=(view==='all'||view==='guarded')?[[colors[0],'Always'],[colors[1],'After quiet'],[colors[2],'After click'],[gold,'Selected']]:
 view==='six'?[[colors[0],'Ordered pair'],[gold,'Selected'],['#8ca6b5','One role per axis']]:
 [[colors[0],'Pair addresses'],[gold,'Chosen prefix'],['#8ca6b5','6 × 6 × 6']];
 $('legend').innerHTML=rows.map(([c,v])=>'<span><b class="dot" style="background:'+c+'"></b>'+v+'</span>').join('');
}
function update(){
 selected=program[n-1];
 const code=Lab.decode(selected), w=program.slice(0,n), state=Lab.trace(w), steps=$('steps');
 steps.replaceChildren();
 program.forEach((w,i)=>{
  const b=document.createElement('button');b.className=i===n-1?'active':i<n?'used':'';b.innerHTML='<small>'+String(i+1).padStart(2,'0')+'</small>'+w;
  b.setAttribute('aria-label','Step '+(i+1)+' cell '+w);b.setAttribute('aria-pressed',i===n-1);
  b.onclick=()=>{stop();n=i+1;update()};steps.append(b)
 });
 set('where','STEP '+n+' / '+program.length);
 $('prev').disabled=n===1;$('next').disabled=n===program.length;$('remove').disabled=program.length===1;$('append').disabled=program.length>=24;
 set('op',code.condition+' · '+code.gate);set('address','Cell '+selected);
 $('digits').innerHTML=code.d.map((v,i)=>'<div class="axis"><strong>'+['x','y','z'][i]+' '+v+'</strong><span>'+(code.pair?labels[code.r[i]]:'Control')+'</span></div>').join('');
 set('residue','('+Lab.encode(w).join(', ')+') mod '+String(3n**BigInt(n)));
 const last=state.transcript.at(-1);
 set('modeText',last==='end'?'An earlier call forced a click. This step is unreachable on the quiet trace.':last==='skip'?'Skipped on the quiet trace. This cell needs an earlier click.':code.pair?'Wire '+code.pair[0]+' takes the first port. Wire '+code.pair[1]+' takes the second. Wire '+(code.r.indexOf(0)+1)+' stays idle.':'Controller step. Output so far is '+(state.emit||'empty')+'.');
 set('fraction',state.frac);
 $('states').innerHTML=state.live.map((ok,i)=>'<i class="'+(ok?'live':'')+'">'+i.toString(2).padStart(3,'0')+'</i>').join('');
 set('outcome',state.dead?'A click is guaranteed.':state.zeros.length===0?'No wire is fixed at zero yet.':(state.zeros.length>1?'Wires '+state.zeros.join(' and ')+' are':'Wire '+state.zeros[0]+' is')+' fixed at zero.');
 $('cell').value=selected;
 if(view!=='all'&&(!code.pair||(code.g&&view!=='guarded')))changeView('all');
 hover='';set('bubble',selected+' · '+code.gate);redraw=true
}
function stop(){clearInterval(timer);timer=null;set('go','Play')}
function edit(cell,app=false){
 stop();if(app){if(program.length>=24)return;program.push(cell);n=program.length}else program[n-1]=cell;
 $('preset').value='3';update()
}
function changeView(mode){view=mode;for(let b of $('views').children)b.setAttribute('aria-pressed',b.dataset.view===mode);hover='';legend();redraw=true}
for(const a of Lab.actions){const o=document.createElement('option');o.value=a.word;o.textContent=a.word+' · '+a.condition+' · '+a.gate;$('cell').append(o)}
$('preset').onchange=e=>{stop();const j=+e.target.value;if(j<3){program=Lab.presets[j].slice();n=1}update()};
$('prev').onclick=()=>{stop();n=Math.max(1,n-1);update()};
$('next').onclick=()=>{stop();n=Math.min(n+1,program.length);update()};
$('go').onclick=()=>{
 if(timer){stop();return}
 if(n>=program.length){n=1;update()}
 set('go','Pause');timer=setInterval(()=>{if(n<program.length){n++;update()}if(n===program.length)stop()},1050)
};
$('replace').onclick=()=>edit($('cell').value);
$('append').onclick=()=>edit($('cell').value,true);
$('remove').onclick=()=>{stop();if(program.length>1){program.splice(n-1,1);n=Math.min(n,program.length);$('preset').value='3';update()}};
for(const b of $('views').children)b.onclick=()=>changeView(b.dataset.view);
$('resetview').onclick=()=>{yaw=.63;pitch=.49;scale=1;orbit=false;$('spin').setAttribute('aria-pressed','false');redraw=true};
$('spin').onclick=()=>{orbit=!orbit;$('spin').setAttribute('aria-pressed',orbit)};
const small=x=>Math.max(-1.42,Math.min(x,1.42)),zoom=x=>Math.max(.68,Math.min(x,2.4));
cv.onpointerdown=e=>{cv.setPointerCapture(e.pointerId);drag=[e.clientX,e.clientY,yaw,pitch,e.pointerId];hover='';redraw=true};
function cursor(e){const box=cv.getBoundingClientRect();return [e.clientX-box.left,e.clientY-box.top]}
function inside(x,y,P){
 let v=false;for(let i=0,j=P.length-1;i<P.length;j=i++){
  let a=P[i],b=P[j];if((a[1]>y)!=(b[1]>y)&&x<(b[0]-a[0])*(y-a[1])/(b[1]-a[1])+a[0])v=!v
 }return v
}
function pick(e){if(view==='nest')return '';const [x,y]=cursor(e);for(let j=hit.length-1;j>=0;j--)if(inside(x,y,hit[j].p))return hit[j].w;return ''}
cv.onpointermove=e=>{
 if(drag){if(e.pointerId!==drag[4])return;yaw=drag[2]+(e.clientX-drag[0])*.009;pitch=small(drag[3]+(e.clientY-drag[1])*.009);redraw=true}
 else {let cur=pick(e);if(hover!==cur){hover=cur;redraw=true}}
};
cv.onpointerup=e=>{if(!drag)return;let diff=Math.hypot(e.clientX-drag[0],e.clientY-drag[1]);drag=null;if(diff<6){const w=pick(e);if(w)edit(w)}redraw=true};
cv.onpointercancel=()=>{drag=null};
cv.onpointerleave=()=>{hover='';redraw=true};
cv.addEventListener('wheel',e=>{e.preventDefault();scale=zoom(scale*Math.exp(-e.deltaY*.001));redraw=true},{passive:false});
cv.onkeydown=e=>{
 const f={ArrowLeft:()=>yaw-=.14,ArrowRight:()=>yaw+=.14,ArrowUp:()=>pitch=small(pitch-.12),ArrowDown:()=>pitch=small(pitch+.12),'+':()=>scale=zoom(scale*1.12),'-':()=>scale=zoom(scale/1.12)}[e.key];
 if(f){e.preventDefault();f();redraw=true}
};
const resize=()=>{W=cv.clientWidth;H=cv.clientHeight;D=Math.min(devicePixelRatio||1,2);cv.width=Math.round(W*D);cv.height=Math.round(H*D);ct.setTransform(D,0,0,D,0,0);redraw=true};
new ResizeObserver(resize).observe(cv);
function path(P,fill,stroke,w=1) {
 ct.beginPath();ct.moveTo(P[0][0],P[0][1]);for(let j=1;j<P.length;j++)ct.lineTo(P[j][0],P[j][1]);
 if(P.length>2)ct.closePath();if(fill){ct.fillStyle=fill;ct.fill()}if(stroke){ct.lineWidth=w;ct.strokeStyle=stroke;ct.stroke()}
}
function color(hex,l,alpha=1){return 'rgba('+[1,3,5].map(i=>Math.min(255,Math.round(l*parseInt(hex.slice(i,i+2),16)))).join(',')+','+alpha+')'}
function textAt(txt,x,y,c,size,bold=false){
 ct.font=(bold?'bold ':'')+size+'px monospace';ct.textAlign='center';ct.textBaseline='middle';ct.fillStyle=c;ct.fillText(txt,x,y)
}
const pairs=Lab.actions.filter(o=>o.pair&&!o.g);
function draw(){
 ct.clearRect(0,0,W,H);ct.lineJoin='round';hit=[];
 const c=Math.cos(yaw),s=Math.sin(yaw),cp=Math.cos(pitch),sp=Math.sin(pitch),zaxis=[cp*s,cp*c,sp],sz=Math.min(W/4.95,(H-36)/4.7)*scale;
 const proj=([x,y,z])=>[W/2+sz*(x*c-y*s),H/2-12+sz*(sp*(x*s+y*c)-cp*z),zaxis[0]*x+zaxis[1]*y+sp*z];
 const edge=(o,i,v)=>o.map((t,j)=>t+(j===i?v:0));
 const box=(pos,side,sty)=>{
   for(let i=0;i<3;i++)for(let u of [-1,1])for(let v of [-1,1]){
    const p=pos.map((x,j)=>x+side*.5*(j===i?-1:j===(i+1)%3?u:v));path([proj(p),proj(edge(p,i,side))],null,sty,.9);
   }
 };
 const cube=(pos,side,col,opacity,w,light)=>{
  let k=side/2;
  for(let i=0;i<3;i++){
   if(Math.abs(zaxis[i])<.001)continue;
   let center=edge(pos,i,k*Math.sign(zaxis[i]));
   let P=[[-1,-1],[1,-1],[1,1],[-1,1]].map(([u,v])=>proj(edge(edge(center,(i+1)%3,u*k),(i+2)%3,v*k)));
   path(P,color(col,[.62,.82,1][i],opacity),color(col,light?1.5:1.16,light?1:Math.min(.78,opacity+.22)),light?1.55:side<.2?.42:.88);
   hit.push({p:P,w})
  }
 };
 for(let j=-3;j<=3;j++){
   path([proj([-1.83,j*.61,-1.6]),proj([1.83,j*.61,-1.6])],null,'#264154',.7);
   path([proj([j*.61,-1.83,-1.6]),proj([j*.61,1.83,-1.6])],null,'#264154',.7)
 }
 box([0,0,0],3,'#43637499');
 const mark=hover||selected;
 const list=view==='all'?Lab.actions:view==='guarded'?Lab.actions.filter(v=>v.pair):pairs;
 let tiles=[];
 if(view==='nest'){
  const end=Math.min(program.length,Math.max(3,n)), start=Math.max(0,end-3), trace=program.slice(start,end);
  let a=0;
  function place(pos,side,l,prefix){
   for(const v of pairs){
    const xyz=v.d.map((u,i)=>pos[i]+(u-1)*side/3);
    const q=prefix&&v.word===trace[l];
    const first=l===0?v.word:a;if(!l)a=v.word;
    if(l===2)tiles.push({pos:xyz,side:side*.276,co:q?gold:first===trace[0]?'#75dec4':'#599abd',alpha:q?1:.89,hot:q,w:first});
    else place(xyz,.948*side/3,l+1,q)
   }
  }
  place([0,0,0],3,0,true);
  set('draglabel','Steps '+(start+1)+'–'+end+' · drag to turn');
  const pre=trace.every(x=>pairs.some(p=>p.word===x));set('bubble',pre?trace.join(' · '):'Only pair words nest');
 }else{
  for(const v of list){
   const hot=mark===v.word,p=v.d.map(i=>i-1),co=hot?gold:colors[v.g];
   tiles.push({pos:p,w:v.word,side:hot?.88:view==='six'?.82:.755,co,alpha:hot?1:view==='six'?.94:.62,hot})
  }
  const v=Lab.decode(mark);set('bubble',list.includes(v)||list.some(t=>t.word===mark)?v.word+' · '+v.gate:'Outside this view');set('draglabel',W<410?'Drag to turn':'Drag to turn · scroll to zoom')
 }
 tiles.sort((a,b)=>proj(a.pos)[2]-proj(b.pos)[2]);
 const focus=tiles.filter(t=>t.hot);
 
 for(let tile of tiles){
   const {pos,side,co,alpha,w,hot}=tile;
   const pt=proj(pos);
   if(hot)continue;
   const overlap=focus.some(o=>{let u=proj(o.pos);return u[2]<pt[2]&&Math.hypot(u[0]-pt[0],u[1]-pt[1])<sz*side*1.33});
   cube(pos,side,co,overlap?.14:alpha,w,false)
 }
 for(let tile of focus){
  const {pos,side,co,alpha,w}=tile;cube(pos,side,co,alpha,w,true)
 }
 if(view!=='nest'){
  const T=tiles.filter(t=>t.hot||view==='six').sort((a,b)=>Number(a.hot)-Number(b.hot));
  for(const tile of T){
    const [x,y]=proj(tile.pos),wide=W<430?36:43;ct.fillStyle=tile.hot?'#402a10ed':'#0a242aed';ct.fillRect(x-wide/2,y-11,wide,22);
    textAt(tile.w,x,y+1,tile.hot?'#ffda94':'#e3fff8',W<430?12:14,true)
  }
 }else {
  let first=program[Math.max(0,n-3)];let A=Lab.decode(first);if(A.pair&&!A.g)box(A.d.map(i=>i-1),.99,'#f9c478bf')
 }
 let origin=[-1.67,-1.67,-1.61];
 for(let a=0;a<3;a++){
  const from=proj(origin),p=proj(edge(origin,a,3.36)),u=proj(edge(origin,a,3.61));
  if(u[1]<12){u[1]=12;p[1]=24} if(u[1]>H-40){u[1]=H-40;p[1]=H-51}
  u[0]=Math.max(10,Math.min(W-10,u[0]));
  path([from,p],null,['#8edccf','#88b9df','#b5a3ed'][a],1.4);
  textAt(['x','y','z'][a],u[0],u[1],'#d9eaef',14,true)
 }
}
let prev=0;
function tick(time){if(orbit&&!drag){yaw+=Math.min(40,time-prev)*.00032;redraw=true}prev=time;
 if(redraw&&W>0){draw();redraw=false}requestAnimationFrame(tick)}
resize();legend();update();requestAnimationFrame(tick);

