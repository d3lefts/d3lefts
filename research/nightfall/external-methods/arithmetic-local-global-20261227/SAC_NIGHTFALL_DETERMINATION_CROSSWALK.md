# Synthetic arithmetic cohomology as a test of the NIGHTFALL calculus

December 27, 2026. Deeper source study following the family 387 intake. Independent AI-assisted mathematical crosswalk and exact finite checks, not a priority claim or independent proof of the BSD manuscripts. The specific imported theorems are conditional on their source proofs.

## 1. The actual bridge, not a resemblance

[Arithmetic tensor geometry](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex), §§1.1–1.2, constructs a resource lower bound for shared indices that persists across simultaneous small Euclidean and modular errors. Equal ranks across every bipartite cut do not determine the shared-index wire functional (diagonal versus little Coppersmith–Winograd example). NIGHTFALL's December 23 [five-layer unification](../../FLAGSHIP_UNIFICATION_20261223.md), Sections A–D and F, had already separated complement-view quotient, directly visible span, generated algebra, finite compositional resource and edit certificates. In particular, for C_L=[3,2,2]^{⊗L}, the directly accessible Weyl span at minimum distance has dimension M(1+3^L), versus M² for the generated algebra; the finite composition filtration is governed by tensor rank. These are different tensor observables and resource models: no identification of their numerical bounds is asserted.

[SAC I](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L140-L550) turns simultaneous pole and diagonal-vanishing conditions into a functorial derived section complex. The two-axis Riemann–Roch identity subtracts the squared spectral seam response from the product of adjusted widths. Fixing one width to zero isolates H¹; translated seams produce cross terms, revealing frequencies that the individual section lengths cannot identify. The source [length-recovery corollary](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8959-L9067) uses an unbounded nonuniform schedule and a nowhere-zero Fourier transform, rather than assuming finitely many queries or absence of aliasing. Its stated proof uses Artin zero results from the release. This is an exact example of a designed joint report, not an analogy to a quantum measurement: conditional restriction isolates the target cohomology degree, composition adds interference, and the observation family separates spectral targets. It belongs in NIGHTFALL's observation-design layer.

## 2. Direct theorem-level finite reduction of SAC II loss

[SAC II](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L654-L815) defines loss of a finite test arrow a:P→Q as log |Q| − log |P| + log |ker a|, i.e. log [Q:im a]. Its capacity is a worst-case minimum restriction loss. This is not the price of buying a report. But for finite linear observations it equals an exact NIGHTFALL target obstruction.

Let V=F_q^n, O:V→U and T:V→W be linear; K=ker O. In the ordinary finite test category, the least loss required to force the target difference to vanish on K is

    cap(K,T) = log [K:K∩ker T] = log |T(K)|
              = (rank [O;T] − rank O) log q.

Proof: any restricting arrow into K on which T vanishes has image contained in K∩ker T. Inclusion of that subspace attains the lower bound. For the sheaf-capacity formulation on the representable finite vector-space site, every map into K pulls back T; loss to impose T=0 is log |im(Tx)|, bounded above by log |T(K)|, attained at x=id. This is a finite representable specialization, not an equivalence of the full synthetic category.

Thus cap=0 iff ker O⊆ker T, precisely NIGHTFALL's factorization criterion. It measures ambiguity remaining on a report fiber, not the number of queries. For uniform V it is H(T(X)|O(X)) in nats. Normalizing by log q gives a dimension δ(T|O).

Additional report R obeys the exact fiber chain identity

    δ((R,T)|O) = δ(R|O) + δ(T|[O;R]).
    δ(T|O) − δ(T|[O;R])
      = dim T(K) + dim R(K) − dim (T,R)(K).

This second expression prices the information about T furnished by R, not R's full output dimension. It is nonnegative and vanishes for a report independent of T on the ambiguity fiber. In any fixed finite menu, minimum-cost exact report selection equals the minimum-cost support with cap=0, equivalently a cover of all differences v with T(v)≠0 by reports nonzero on v. This is the finite exact relative-capacity version of NIGHTFALL's [Theorem 8 and robust selection](../../flagship-december-checkpoint-20261226/determination-under-evolution-19.2/Source/The_Price_of_a_Missing_Correlation.tex), not a replacement for its compact-convex bounded-error minimax theorem or the edition-20 intervention result. Future interventions may change the report/target map; monotonicity of cap for added fixed reports does not prove monotonic prices when the admissible experiment changes.

### Exact bridge to the edit certificate

For an injective linear code Φ:V→F_q^P with coordinate forms ℓ_i, define O_E to be the coordinates outside erased set E. The worst relative capacity for a full target at edit budget r−1 is

    D_r = max_{|E|≤r−1} dim ker O_E.

D_r=0 iff every nonzero codeword has weight ≥r, equivalently r≤d(C). Extend scalars to an infinite field containing F_q; the archived point theorem F1 proves exactly J_r({0})=m^r iff r≤d(C). Therefore zero capacity under all erasures is equivalent to saturation of the NIGHTFALL point obstruction ideal at that order. This is an explicit bridge between the finite SAC loss and the certified NIGHTFALL edit filtration. The corresponding extension to general nonlinear/nonreduced edit ideals is NOT implied. For relative targets replace the kernel dimension by dim T(ker O_E); an erasure/corruption budget s,t requires each target-changing difference to change at least s+2t+1 reports (joint observation error balls intersect otherwise).

### Tensor amplification of residual capacity

For factor maps O_i,T_i, set t_i=rank T_i, δ_i=δ(T_i|O_i), and use the tensor observations O_1⊗O_2 and tensor target T_1⊗T_2. Then

    δ_12 = t_1 t_2 − (t_1−δ_1)(t_2−δ_2).

Indeed δ_i=t_i−dim(row O_i ∩ row T_i). For subspaces A_i,B_i, (A_1⊗A_2)∩(B_1⊗B_2)=(A_1∩B_1)⊗(A_2∩B_2), by choosing a basis adapted to each pair of subspaces. This yields the formula and iterated version δ=∏t_i−∏(t_i−δ_i). For nonzero targets the fractional defect is 1−∏(1−δ_i/t_i). This is an exact rank-level law for tensor-product **linear maps**, not a law for arbitrary subspace edit ideals or general quantum channel minimax error. Compare NIGHTFALL's point tensor threshold F2 (a different invariant). Classical linear algebra supplies the proof; no claim of global novelty.

## 3. Why the full arithmetic construction goes beyond ordinary linear rank

[SAC II, cohomological product formula with defect](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L3123-L3335): for a map F:C→D whose realization at one place is a quasi-isomorphism, their theorem implies the same at every place, but the arithmetic cone can retain rank-zero uniquely divisible finite groups. The total determinant change d_v obeys

    Σ_v d_v(F) = Σ_j (−1)^j ℓ H^j(Cone F).

The example 0→J for a nonzero invisible group of length one is locally invertible at every place but has defect 1. For J placed in two adjacent degrees, the total defect is zero without global exactness. Their next theorem [Defect in one degree](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L3335-L3447) recovers the largest rank-zero cohomology subobject using normalized determinants on saturated coimage/image. This is the precise arithmetic manifestation of NIGHTFALL's separation of observational quotient from structural/certificate layer: **even complete local rank observations and a vanishing scalar global alternating invariant do not determine exactness**.

Let E=Cone F under the source hypotheses. For each integer k, apply their product formula to 0→τ_{≤k} E. Exact realization commutes with cohomology and good truncations, so each truncated complex is still locally acyclic. Its determinant total is D_k=Σ_{j≤k}(−1)^j ℓH^j(E). The grade ledger recovers ℓH^k(E)=(−1)^k(D_k−D_{k−1}). Since length is faithful on these finite groups, all grades vanish iff F is an arithmetic quasi-isomorphism. Alternatively one can use the total nonnegative even and odd lengths; computing these is not costless. This is a report-design consequence of their theorem (they already provide one-degree defect tests), not a new proof of the product formula. A single alternating scalar cannot certify zero if both parities can occur.

[SAC III](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/build/main.tex#L326-L532) constructs a marked semiabelian period matrix including height directions; an integral Selmer determinant must use the compatible marks. [SAC IV, §5](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/build/main.tex#L1777-L1863) makes the obstruction decisive: relative comparisons leave an unknown degree per geometric isogeny orbit. A common arithmetic Lie-coordinate isomorphism kills the degree by the product formula. A merely locally invertible forward map from the rank-one lattice powers into the Lie quotient would leave precisely a positive cokernel length. The authors expressly need both directions of the arithmetic comparison. This identifies what their claimed BSD argument requires beyond matching local data.

For NIGHTFALL the immediate open research target is a derived determination/certificate ledger: given a specified observation functor and permitted tests, separate visible quotient, globally invisible graded defects, and the cost of a test certifying exactness. The finite loss, tensor and edit identities above provide exact base cases; the source gives an arithmetic realization in which conventional rank loses the decisive invariant. Do not identify rank-zero arithmetic groups with physical unobservable states, assert unrestricted physical positivity, or claim our existing edit ideals already prove BSD.

## 4. Exact finite check (executed in V8)

Independent image cardinality enumeration versus modular Gaussian elimination: 32,768 binary 3-dimensional cases; 59,049 ternary 2-dimensional cases. Tensor residual law: 65,536 binary pairs of 2×2 linear-map pairs. Graded alternating test: 15,625 six-grade vectors with lengths 0..4, 1,750 nonzero vectors invisible to total Euler defect. Total 172,978 cases. Code below is self-contained in JS (wrap final expression in console.log for Node.js). No Lean replay or proof of upstream cohomological hypotheses is represented here.

```javascript
// Exact finite transfer checks: SAC II relative loss and NIGHTFALL observation fibers.
// Runs in Node.js; no dependencies.
function vectors(q,n){return Array.from({length:q**n},(_,v)=>Array.from({length:n},()=>{let z=v%q;v=Math.floor(v/q);return z}))}
function rank(rows,q,n){let a=rows.map(r=>r.slice()),k=0;for(let c=0;c<n;c++){let j=a.findIndex((r,i)=>i>=k&&r[c]);if(j<0)continue;[a[k],a[j]]=[a[j],a[k]];let inv=Array.from({length:q},(_,i)=>i).find(i=>i*a[k][c]%q===1);a[k]=a[k].map(x=>x*inv%q);for(let i=k+1;i<a.length;i++){let m=a[i][c];a[i]=a[i].map((x,h)=>(x-m*a[k][h]+q*q)%q)}k++}return k}
function image(K,rows,q){return new Set(K.map(x=>rows.map(r=>r.reduce((s,c,i)=>s+c*x[i],0)%q).join(","))).size}
function chk(q,n){const X=vectors(q,n);let cases=0,positiveGain=0,zeroGain=0;for(const o of X)for(const p of X){let O=[o,p],k=rank(O,q,n),K=X.filter(x=>image([x],O,q)===1&&O.every(r=>r.reduce((s,c,i)=>s+c*x[i],0)%q===0));for(const t of X)for(const u of X)for(const r of X){let T=[t,u],R=[r],Kp=K.filter(x=>r.reduce((s,c,i)=>s+c*x[i],0)%q===0);
let a=rank([...O,...T],q,n)-k,b=rank([...O,...R],q,n)-k,d=rank([...O,...R,...T],q,n)-k,e=rank([...O,...R,...T],q,n)-rank([...O,...R],q,n);
if(image(K,T,q)!==q**a||image(K,R,q)!==q**b||image(K,[...R,...T],q)!==q**d||image(Kp,T,q)!==q**e||d!==b+e||a-e!==a+b-d||a-e<0)throw Error("mismatch");cases++;if(a-e)positiveGain++;else zeroGain++;
}}return {q,n,cases,positiveGain,zeroGain}}
function gradeCheck(){let cases=0,hidden=0;for(const h of vectors(5,6)){let d=h.map((_,i)=>h.slice(0,i+1).reduce((s,v,j)=>s+(j%2?-v:v),0));let recovered=d.map((v,i)=>(i%2?-1:1)*(v-(i?d[i-1]:0)));if(recovered.some((v,i)=>v!==h[i]))throw Error("grade mismatch");if((h.every(v=>v===0))!==(h.reduce((s,v)=>s+v,0)===0))throw Error("positive detection");if(d[5]===0&&h.some(v=>v))hidden++;cases++}return {cases,hidden}}
function tensorCheck(q){let X=vectors(q,2),maps=[];for(const a of X)for(const b of X)maps.push([a,b]);let pairs=[];for(const O of maps)for(const T of maps){let t=rank(T,q,2),o=rank(O,q,2),d=rank([...O,...T],q,2)-o;pairs.push({O,T,t,d})}
let cases=0;const ten=(A,B)=>A.flatMap(a=>B.map(b=>a.flatMap(x=>b.map(y=>x*y%q))));
for(const a of pairs)for(const b of pairs){let O=ten(a.O,b.O),T=ten(a.T,b.T);let d=rank([...O,...T],q,4)-rank(O,q,4);if(d!==a.t*b.t-(a.t-a.d)*(b.t-b.d))throw Error("tensor mismatch");cases++}return {q,cases}}
const result={tensor:[tensorCheck(2)],finite:[chk(2,3),chk(3,2)],grades:gradeCheck()};JSON.stringify(result)
```

Output:
```json
{"tensor":[{"q":2,"cases":65536}],"finite":[{"q":2,"n":3,"cases":32768,"positiveGain":12747,"zeroGain":20021},{"q":3,"n":2,"cases":59049,"positiveGain":14272,"zeroGain":44777}],"grades":{"cases":15625,"hidden":1750}}
```
