// Exact order-four Walsh-table diagnostic. From any directory:
// node PATH/check_orbit_walsh.mjs
// Uses only Node builtins; no optimizer, floating tolerances, or Lean trust extension.
import {readFileSync} from "node:fs";
import assert from "node:assert/strict";

function checkOrbitWalsh(data, table) {
  const rows = [...table.matchAll(/⟨(\d+), (\d+), (\d+), (-?\d+), (-?\d+), (-?\d+), (-?\d+), (-?\d+)⟩/g)]
    .map((m) => m.slice(1).map(Number));
  assert.equal(rows.length, 30);
  const words = [...data.matchAll(/^\s*\|\s+\d+\s*=>\s*(\d{100,})$/gm)].map((m) => BigInt(m[1]));
  assert.equal(words.length, 1024);
  const N = 65536;
  const label = Uint8Array.from({length: N}, (_, x) => Number((words[x >>> 6] >> BigInt(13 * (x & 63))) & 31n));
  const size = new Uint32Array(rows.length);
  for (const i of label) {
    assert(i < rows.length);
    size[i]++;
  }
  for (const [i, [rep, , s]] of rows.entries()) {
    assert.equal(label[rep], i);
    assert.equal(size[i], s);
  }

  // Same eleven linear maps as orbitGenerator. J swaps the basis
  // vectors in all four factors. J s J transposes every local shear.
  const pairs = [
    [21845,43690,1,0], [13107,52428,2,0], [3855,61680,4,0], [255,65280,8,0],
    [8738,17476,1,39321], [3084,12336,2,50115], [240,3840,4,61455],
  ];
  function gen(g,x) {
    const [lo,hi,d,stay] = pairs[g < 8 ? g >> 1 : g - 4];
    if (g < 8 && (g & 1)) return x ^ ((x & hi) >>> d);
    return ((x & lo) << d) ^ ((x & hi) >>> d) ^ (x & stay);
  }
  const J = (x) => gen(6,gen(4,gen(2,gen(0,x))));
  const tr = (g,x) => g < 8 && (g & 1) ? J(gen(g,J(x))) : gen(g,x);
  const parity = new Uint8Array(N);
  for (let x=1; x<N; x++) parity[x] = parity[x >>> 1] ^ (x & 1);
  for (let g=0; g<11; g++) {
    for (let x=0; x<N; x++) {
      assert.equal(label[gen(g,x)],label[x]);
      assert.equal(label[tr(g,x)],label[x]);
    }
    for (let i=0; i<16; i++) for (let j=0; j<16; j++) {
      assert.equal(parity[gen(g,1 << i) & (1 << j)],parity[(1 << i) & tr(g,1 << j)]);
    }
  }

  // Each pair is [orbit representative, SCALE * pointwise weight].
  // The dual weights below were recovered by exact table inversion;
  // match them to the frozen manuscript before promoting either dual.
  const specs = [
    ["p3",15552, [[0,15552],[1,4416],[6,1152],[24,576],[384,288],[386,40],[406,30]]],
    ["p4",1296, [[0,53136],[1,3888],[107,324]]],
    ["d3",7776, [[278,648],[360,162],[1632,432],[1650,54],[1712,216],[27581,1296]]],
    ["d4",53136, [[1643,126],[5737,216]]],
    ["star",1881792, [[0,1881792],[1,534336],[6,129696],[24,55416],[300,180],
      [384,30048],[386,3136],[406,4752],[1643,4848],[1656,2320],[1713,104],[5737,2400]]],
  ];
  const ix = new Map(rows.map(([rep],i) => [rep,i]));
  const result = [];
  for (const [j,[name,scale,spec]] of specs.entries()) {
    const coeff = new Int32Array(rows.length);
    for (const [rep,a] of spec) {
      assert(ix.has(rep));
      coeff[ix.get(rep)] = a;
    }
    const a = Int32Array.from(label, i => coeff[i]);
    // All inputs are nonnegative integers and this L1 bound bounds
    // every intermediate signed partial sum. Int32 arithmetic stays exact.
    const l1 = rows.reduce((s,r,i)=>s+r[2]*coeff[i],0);
    assert(l1 < 2**31);
    for (let stride=1; stride<N; stride*=2) {
      for (let b=0; b<N; b+=2*stride) for (let i=b; i<b+stride; i++) {
        const x=a[i], y=a[i+stride];
        a[i]=x+y; a[i+stride]=x-y;
      }
    }
    for (let u=0; u<N; u++) assert.equal(a[u],rows[label[u]][3+j], `${name}: mask ${u}`);
    result.push({name,scale,masks:N,zero:a[0]});
  }
  return result;
}

const read = (path) => readFileSync(new URL(path,import.meta.url),"utf8");
console.log(checkOrbitWalsh(read("./project/GEOrbitWitnessData.lean"),read("./project/GEOrbitTable.lean")));
