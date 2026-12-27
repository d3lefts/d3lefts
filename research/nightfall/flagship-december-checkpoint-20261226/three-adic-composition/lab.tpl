<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover"><title>3-adic composition · NIGHTFALL</title>
<style>
:root{color-scheme:dark;--bg:#08151d;--tile:#0d202b;--stroke:#28404c;--soft:#adc1ca;--t:#6ee4c6;--gold:#ffc777;--lav:#b3adff;--blue:#7fc6fb;--ink:#f2f6f2;--mono:'SFMono-Regular',Consolas,'Liberation Mono',monospace}
*{box-sizing:border-box}
body{background:radial-gradient(ellipse at 26% 29%,#102937,transparent 58%),var(--bg);color:var(--ink);margin:0;font:15px/1.5 system-ui,'Segoe UI',sans-serif;min-height:100vh}
main{max-width:1320px;margin:auto;padding:23px clamp(18px,3.2vw,52px) 30px}
header,.row,.bar,.smallrow,.keys,.seg{display:flex;align-items:center;gap:10px}
header,.bar,.smallrow{justify-content:space-between}
header{padding-bottom:17px;border-bottom:1px solid var(--stroke)}
.tag,.small,.eyebrow{font:600 11px/1.4 var(--mono);color:var(--soft);letter-spacing:.1em;text-transform:uppercase}
.logo{letter-spacing:.2em;font-size:12px;font-weight:740}
.brand{width:31px;height:31px}
.status{color:var(--t);letter-spacing:.08em}
button,select,summary{cursor:pointer;font:inherit;color:inherit}
button,select{border-radius:8px;border:1px solid var(--stroke);background:#102731;padding:8px 11px;font-size:13px;line-height:1.4;transition:background .15s ease}
button:hover,select:hover{background:#1c3944}
button:focus-visible,select:focus-visible,summary:focus-visible,canvas:focus-visible{outline:2px solid var(--gold);outline-offset:3px}
button[aria-pressed=true]{background:#214339;border-color:#66d2b5;color:#9bf7db}
button:disabled{cursor:default;opacity:.4}
h1,h2,p{margin:0}
h1{font:normal clamp(31px,4.1vw,54px)/1.1 Georgia,serif;letter-spacing:-.04em}
.intro{padding:24px 0 20px;display:flex;align-items:center;justify-content:space-between;gap:1em}
.intro p{color:var(--soft);margin-top:8px;max-width:64ch;font-size:14px}
.eq{color:var(--t);font:normal 23px/1.4 Georgia,serif;white-space:nowrap}
.headformula{border-left:2px solid var(--stroke);padding-left:22px}
.eq sub{font-size:15px}.math{font-family:Georgia,serif;font-size:17px}
.grid{display:grid;grid-template-columns:minmax(0,1.55fr) minmax(361px,1fr);gap:16px}
.tile{background:rgba(12,31,41,.94);border:1px solid var(--stroke);border-radius:18px;overflow:hidden;min-width:0}
.viewer{display:flex;flex-direction:column}
.tools{padding:16px;flex-wrap:wrap;gap:8px}
.seg{gap:3px;padding:3px;border:1px solid var(--stroke);border-radius:10px;background:#091921}
.seg button{background:transparent;border:1px solid transparent;color:var(--soft);padding:6px 10px;border-radius:6px;font-weight:550}
.seg button[aria-pressed=true]{background:#203e4a;color:white;border-color:#345866}
.maincanvas{flex:1;min-height:407px;position:relative;background:radial-gradient(ellipse at 48% 48%,#193847 0%,#0b1e29 69%)}
canvas{width:100%;height:100%;position:absolute;inset:0;cursor:grab;touch-action:none}
canvas:active{cursor:grabbing}
.floating{pointer-events:none;position:absolute;bottom:15px;left:18px;right:18px;display:flex;justify-content:space-between;align-items:center;gap:8px;color:#c4d2d6;font-size:12px}
#bubble{font:13px var(--mono);color:var(--gold);padding:6px 10px;border-radius:6px;background:#0a1a24e8;border:1px solid #4b4841}
.legend{padding:14px 18px;border-top:1px solid var(--stroke);display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:9px;font-size:12px;color:var(--soft)}
.legend span{display:flex;align-items:center;gap:7px}
.dot{display:inline-block;width:9px;height:9px;background:var(--t);border-radius:2px}
.panel{padding:20px 21px}
h2{font-size:20px;letter-spacing:-.025em;font-weight:600}
#preset{max-width:100%;font:14px system-ui;padding:10px;flex:1}
#go{min-width:73px;color:#082720;background:var(--t);font-weight:650;padding:10px 13px}
#prog{margin:15px 0 13px}
#steps{display:flex;gap:5px;flex-wrap:wrap}
#steps button{border:1px solid var(--stroke);min-width:36px;flex:1;max-width:82px;font:600 14px var(--mono);padding:8px 4px;background:#102732;white-space:nowrap}
#steps button.used{color:var(--t);background:#103431}
#steps button.active{color:#182028;background:var(--gold);border-color:var(--gold)}
#steps small{display:block;font-size:10px;opacity:.78;margin-bottom:3px}
.controlbar{margin-top:11px;justify-content:space-between}
.eyebrow{color:var(--t)}
#where{font:12px var(--mono);color:var(--soft)}
hr{border:0;border-top:1px solid var(--stroke);margin:16px 0}
.statbox{display:grid;grid-template-columns:1fr 1fr 1fr;gap:7px;margin:9px 0}
.axis{padding:9px 12px;border:1px solid #28434f;border-radius:9px;background:#091b25}
.axis strong{display:block;font:24px/1.2 var(--mono);color:var(--ink);letter-spacing:-.04em}
.axis span{color:var(--soft);font-size:12px}
#residue{font:13px/1.45 var(--mono);color:var(--t);overflow-wrap:anywhere}
#op{color:var(--gold);font:15px var(--mono)}
#modeText,.hint{font-size:13px;color:var(--soft)}
#modeText{min-height:2.9em;margin-top:5px}
.preview{background:#091a22;padding:13px 14px;border-radius:10px;margin-top:13px}
#outcome{font-size:16px;font-weight:630;margin:7px 0;line-height:1.32}
#fraction{font:19px var(--mono);color:var(--gold);max-width:50%;overflow-wrap:anywhere;font-size:clamp(12px,1.3vw,18px)}
.states{display:grid;grid-template-columns:repeat(8,1fr);gap:4px;margin:10px 0 8px}
.states i{border-radius:4px;background:#152a33;color:#81929d;text-align:center;line-height:24px;font:11px/25px var(--mono)}
.states .live{background:#1f534f;color:#97f1d5}
#editor{margin-top:10px;display:flex;gap:5px;align-items:center;flex-wrap:wrap}
#cell{flex:1;min-width:0;max-width:100%;width:157px}
.foot{display:grid;grid-template-columns:repeat(3,1fr);margin:18px 0;gap:15px}
.foot article{padding:19px 19px 20px;border-left:1px solid #31515e;background:linear-gradient(120deg,#122833,transparent);border-radius:0 10px 10px 0}
.foot p,details p,details li{font-size:14px;color:var(--soft);margin-top:7px}
.foot h2{font-size:16px}
details{padding:16px 20px;margin:12px 0;border:1px solid var(--stroke);border-radius:10px}
details p{max-width:100ch;margin:12px 0}
a{color:var(--t)}
#caption{display:none}
footer{padding:11px 0;color:#91abb4;font:12px/1.6 var(--mono)}
@media(max-width:970px){.headformula{display:none}.panel{padding:16px}.maincanvas{min-height:360px}.foot{gap:7px}.tools{justify-content:center}.seg button{font-size:12px;padding:6px}}
@media(max-width:790px){.grid,.foot{grid-template-columns:1fr}.maincanvas{min-height:0;height:clamp(296px,91vw,465px);flex:auto}.intro{padding:19px 0 15px}.intro p{font-size:13px}.headextra{display:none}.legend{padding:10px 13px}.tools{padding:10px;justify-content:space-between}.foot{gap:10px}.floating{bottom:8px;left:12px;right:12px;font-size:11px}.panel{padding:17px}.tile{border-radius:13px}main{padding:15px 13px}.grid{gap:13px}.statbox{gap:5px}#steps button{min-width:38px}#caption{display:block;color:var(--t);font:15px Georgia,serif;margin-top:8px}.axis{padding:8px}#resetview{font-size:12px}.small{font-size:10px}}
@media(max-width:410px){.tools{justify-content:center}.tag{font-size:10px}.intro p{max-width:35ch}.states i{font-size:10px}.logo{font-size:11px}.legend{font-size:11px}.controlbar button{padding:7px}.softnote{display:none}.axis span{font-size:11px}}
</style></head><body>
<main>
<header><div class="row logo"><svg class="brand" viewBox="0 0 36 36" fill="none" stroke="#6ee4c6" stroke-width="1.65"><path d="M18 2 32 10 32 26 18 34 4 26 4 10Z M4 10 18 18 32 10 M18 18 18 34"/><path stroke="#ffc777" d="M11 6 25 14 25 29 M11 30 11 14 25 6"/></svg>NIGHTFALL<span class="headextra tag"> / Observation lab</span></div><div class="tag status">Interactive model · 01</div></header>
<div class="intro"><div><h1>3-adic composition</h1><p>Three axes store a sequence of instructions. Rotate the cube, select a cell, then step through the exact three-wire experiment.</p><div id="caption">Gₐ(x, y, z) = (3z + a, x, y)</div></div>
<div class="headformula"><div class="eyebrow">One level · three trits</div><div class="eq">G<sub>a</sub> ∘ G<sub>b</sub> ∘ G<sub>c</sub> = (a, b, c) + 3 id</div></div></div>
<div class="grid">
<section class="tile viewer" aria-label="Interactive cube">
<div class="bar tools"><div class="seg" id="views"><button data-view="all" aria-pressed="true">27 cells</button><button data-view="guarded" aria-pressed="false">18 calls</button><button data-view="six" aria-pressed="false">6 pairs</button><button data-view="nest" aria-pressed="false">Nested</button></div>
<div class="row"><button id="spin" aria-pressed="false">Orbit</button><button id="resetview" aria-label="Restore camera">Reset view</button></div></div>
<div class="maincanvas"><canvas id="cube" tabindex="0" role="img" aria-label="Rotatable 3D diagram. Use arrows to rotate, plus or minus to zoom. All cells can also be selected in the program editor."></canvas>
<div class="floating"><span id="draglabel">Drag to turn<span class="softnote"> · scroll to zoom</span></span><span id="bubble"></span></div></div>
<div class="legend" id="legend"></div>
</section>
<section class="tile panel">
<div class="smallrow"><h2>Run a word</h2><span id="where"></span></div>
<div id="prog" class="row"><select id="preset" aria-label="Example program"><option value="0">One clean wire · 5 calls</option><option value="1">Two clean wires · 7 calls</option><option value="2">Force a click · 10 calls</option><option value="3">Custom word</option></select><button id="go">Play</button></div>
<div id="steps"></div>
<div class="row controlbar"><div class="row"><button id="prev" aria-label="Previous step">←</button><button id="next" aria-label="Next step">→</button></div><span class="hint">Select a step to inspect it</span></div>
<hr>
<div class="smallrow"><span class="eyebrow" id="address">Active cell</span><span id="op"></span></div>
<div class="statbox" id="digits"></div>
<div id="residue"></div><p id="modeText"></p>
<div class="preview" aria-live="polite"><div class="smallrow"><span class="small">No click so far</span><span id="fraction"></span></div><div class="states" id="states"></div>
<div id="outcome"></div>
<p class="hint">The fraction assumes a maximally mixed input. Lit labels mark the computational basis support of the quiet branch. A click always clears the addressed pair.</p></div>
<div id="editor"><select id="cell" aria-label="Choose an address for editing"></select><button id="replace">Set</button><button id="append">Append</button><button id="remove" title="Remove selected step">Delete</button></div>
</section>
</div>
<div class="foot">
<article><h2>Write a digit</h2><p class="math">Gₐ(x, y, z) = (3z + a, x, y)</p><p>Applying the three maps from right to left adds one layer. The first step occupies the least significant place on each axis. Keep the length, even when the address ends in zeros.</p></article>
<article><h2>Read the three axes</h2><p>Add the three cell digits modulo 3 to find the guard. Subtract the guard from the last digit modulo 3. The resulting roles are idle (0), first port (1) and second port (2). Three equal roles give a controller instruction.</p></article>
<article><h2>Test the third axis</h2><p>The six unconditional pair cells form a plane. Each pair has three possible guards. At one instruction per step, two trits give only nine addresses for 18 distinguishable actions. Three trits suffice.</p></article>
</div>
<details><summary>How to explore all 27 cells</summary>
<p>Each axis has three positions, numbered from zero. Tap a visible cell to replace the selected step. For a hidden cell, use the address selector and Set. Append inserts a cell at the end. Custom words can hold up to 24 instructions in this viewer. Choose a preset to restore it.</p>
<p>In the 18-call view, every cell with different first and second digits addresses a pair. The other nine cells are reserved for the classical controller. The guard is 0 for always, 1 after a quiet result, and 2 after a click. The initial result is quiet. Equal roles 000, 111, 222 mean wait, emit 0 or emit 1. These instructions leave the result flag unchanged. An instruction behind a false guard does nothing. The displayed test stops at the first click, so after-click instructions are skipped on the all-quiet trace. A controller that continues beyond clicks could use all three guards.</p>
<p>In the read-only nested view each of the six unconditional pair cells contains six smaller copies. Gold marks the displayed address. The unguarded cells lie on a plane because their three digits always sum to 3. Only the first three levels are drawn at once. Step forward to move the viewing window. This drawing uses gaps and reverses ternary place values so that earlier steps look larger. Distance in the actual 3-adic model depends on the first differing layer.</p>
</details>
<details><summary>Why does the width depend on the test?</summary>
<p>An open test sets the incoming flag and keeps all quantum outputs. Different guards can be separated using 111 on the three wires. Different unordered pairs can be separated by setting exactly one of the pairs to 11. For opposite orders on the same pair, an input superposition in the quiet subspace gives orthogonal outputs. The accompanying proof constructs it.</p>
<p>There are 18 pairwise perfectly distinguishable choices. The separating test can depend on the two candidates. With deterministic messages, a fixed start-up allowance and one input symbol per step on each ternary stream, two streams eventually force collisions because 18ⁿ outgrows 9ⁿ. Three streams keep pace. More time per step lets one stream carry the same word. A randomized encoder can lower the two-stream error to ¼ with a block code. The paper gives a separate three-stream lower bound for arbitrarily high accuracy.</p>
<p>The viewer follows a single closed experiment that stops at the first click. Its observable histories can merge. The width proof concerns the open test above.</p>
</details>
<details><summary>What is exact in the simulation?</summary>
<p>On the ordered pair 00, 01, 10, 11, the quiet matrix is block diagonal with blocks √X, (−3+4i)/5, and 0. The two diagonal entries of √X are (1+i)/2 and the off-diagonal entries are (1−i)/2. The click matrix sends 11 to 00 and kills the other three inputs.</p>
<p>The viewer multiplies the quiet matrices using integer real and imaginary parts scaled by 10 per call. Squared matrix entries give the exact trace weight on the maximally mixed input. A zero row excludes that output on every input. A completely zero matrix forces a click. Quiet-branch zero wires and guaranteed clicks are statements about the ideal instrument. The viewer does not run a quantum processor.</p>
<p>Three trit writers suffice for the address system. A separate physical construction uses this one joint two-wire instrument on addressed pairs, arbitrary scratch memory and finite classical control. It approximates any finite qubit instrument at a requested nonzero tolerance with a suitable finite word or tree. The three-wire panel demonstrates its initialization routine.</p>
</details>
<footer>NIGHTFALL Research &nbsp; / &nbsp; Determination Under Evolution &nbsp; / &nbsp; 26 December 2026</footer>
</main><script>
/*ENGINE*/
</script><script>
/*SCENE*/
</script></body></html>
