// NIGHTFALL, 2026-12-18. Original finite calibration; no imported source.
// Labels 1..N with N denoting cyclic zero. Requires Node.js, no dependencies.
"use strict";
const assert = require("node:assert/strict");
const expectedPeriods = [1, 2, 4, 4, 8, 8, 8, 8];
let previous = null, totalLD = 0, totalProjection = 0;
for (let s = 1; s <= expectedPeriods.length; s++) {
  const N = 2 ** s;
  const A = Array.from({length: N + 1}, () => new Int32Array(N + 1));
  for (let b = 1; b <= N; b++) A[N][b] = b;
  // Descending rows; a*(b+1)=(a*b)*(a*1).
  for (let a = N - 1; a >= 1; a--) {
    A[a][1] = a + 1;
    for (let b = 1; b < N; b++) {
      const h = A[a][b];
      assert(h > a && h <= N, "row dependency not constructed");
      A[a][b+1] = A[h][a+1];
    }
  }
  // Direct checker of the defining identities, not the construction recurrence.
  let firstReturn = 1;
  while (firstReturn <= N && A[1][firstReturn] !== N) firstReturn++;
  let period = 0;
  for (let d = 1; d <= N; d++) {
    let ok = true;
    for (let b = 1; b <= N; b++) {
      if (A[1][b] !== A[1][1+(b+d-1)%N]) { ok = false; break; }
    }
    if (ok) { period = d; break; }
  }
  assert.equal(period, firstReturn);
  assert.equal(period, expectedPeriods[s-1]);
  for (let a = 1; a <= N; a++) {
    assert.equal(A[a][1], a % N + 1);
    for (let b = 1; b <= N; b++) {
      assert(A[a][b] >= 1 && A[a][b] <= N);
      for (let c = 1; c <= N; c++) {
        if (A[a][A[b][c]] !== A[A[a][b]][A[a][c]]) throw Error("LD failure");
      }
    }
  }
  totalLD += N ** 3;
  if (previous) {
    const M = N / 2, reduce = x => (x-1)%M+1;
    for (let a = 1; a <= N; a++) for (let b = 1; b <= N; b++) {
      assert.equal(reduce(A[a][b]), previous[reduce(a)][reduce(b)]);
    }
    totalProjection += N*N;
  }
  console.log("level="+s+" size="+N+" period="+period);
  previous = A;
}
assert.equal(totalLD, 19173960);
assert.equal(totalProjection, 87376);
console.log("PASS: "+totalLD+" left-distributivity triples; "+totalProjection+" projection pairs.");
