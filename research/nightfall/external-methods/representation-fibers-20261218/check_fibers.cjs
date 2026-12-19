// Synthetic finite observation model; no Unicode payload or execution.
"use strict";
const assert = require("node:assert/strict");
const states = [];
for (let visible=0;visible<4;visible++) {
  for(let a=0;a<3;a++) for(let b=0;b<3;b++)
    for(let c=0;c<3;c++) for(let d=0;d<3;d++)
      states.push({visible,hidden:[a,b,c,d]});
}
let pairs=0, collisions=0, hiddenTaskDisagreements=0, visibleTaskDisagreements=0;
for(let i=0;i<states.length;i++) for(let j=i+1;j<states.length;j++){
  const x=states[i],y=states[j]; pairs++;
  if(x.visible!==y.visible) continue;
  collisions++;
  if(x.hidden[0]!==y.hidden[0]) hiddenTaskDisagreements++;
  if(x.visible%2!==y.visible%2) visibleTaskDisagreements++;
}
assert.equal(states.length,324);
assert.equal(pairs,52326);
assert.equal(collisions,12960);
assert.equal(hiddenTaskDisagreements,8748);
assert.equal(visibleTaskDisagreements,0);
console.log(JSON.stringify({states:states.length,pairs,collisions,hiddenTaskDisagreements,visibleTaskDisagreements}));
