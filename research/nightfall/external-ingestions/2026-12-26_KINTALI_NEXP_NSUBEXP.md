# Kintali / Pei — subexponential nondeterministic time versus nonuniform NC¹
External intake · 2026-12-26 · AI-assisted notes and bounded internal arithmetic check; not a NIGHTFALL theorem.

## Source, claims, and evidence

- Shiva Kintali, *NEXP ⊄ TC⁰_nu; NSUBEXP ⊄ NC¹_nu*, dated December 25, 2026, 44 pp. [Author PDF](https://shivakintali.github.io/papers/NEXP.pdf); [versioned Hexagon record](https://hexagonmath.org/2612.08020v1), posted December 26, CC BY 4.0. Author discloses model assistance, partial human review and AI checking.
- Thm 1.1: NEXP ⊄ TC⁰_nu. Thm 1.2: NSUBEXP ⊄ NC¹_nu, where NSUBEXP = intersection over ε>0 of NTIME(2^(n^ε)). One language, not a separate language for each ε. These are superpolynomial worst-case nonuniform circuit lower bounds, not a separation of P versus NP or NC¹ versus TC⁰. Theorem 1.2 implies Theorem 1.1 by the ordinary inclusions NSUBEXP ⊆ NEXP and TC⁰_nu ⊆ NC¹_nu. By formula balancing and Barrington, the stronger result also excludes every polynomial-size Boolean formula family and polynomial-length width-five branching-program family for the witness language.
- Independent external development: Yan Ru Pei, [A Lean proof that NSUBEXP escapes nonuniform NC¹](https://peabrane.github.io/files/papers/nsubexp-nc1-lean.html), December 26, DOI [10.5281/zenodo.25658789](https://doi.org/10.5281/zenodo.25658789). Source pinned to commit `bf0c051b9846a73c44347ded245cbba829d8864d`. Inspected [Front/Separation.lean](https://github.com/PeaBrane/nsubexp-nc1-lean/blob/bf0c051b9846a73c44347ded245cbba829d8864d/Front/Separation.lean) and [published axiom transcript](https://raw.githubusercontent.com/PeaBrane/nsubexp-nc1-lean/bf0c051b9846a73c44347ded245cbba829d8864d/audit/separation.txt): endpoint `Front.nsubexp_not_subset_nc1 : ∃ L ∈ Delay.NSUBEXP, L ∉ Complexity.NC 1`, with only `propext`, `Classical.choice`, `Quot.sound` in that transcript. The transcript prints both class definitions. The [pinned README](https://raw.githubusercontent.com/PeaBrane/nsubexp-nc1-lean/bf0c051b9846a73c44347ded245cbba829d8864d/README.md) reports Lean 4.38.0-rc2, CSLib Frontier pin `df1480dcbc971deebbb4a30042a34efba6b6e9e0`, and a full timed verifier construction. This is an **external reported kernel receipt, inspected but not independently replayed**; no claim about NIGHTFALL's own Lean runner or complete human peer review. Pei's proof uses a different reduction to the principal summation mechanism; it is evidence for the endpoint, not a line-by-line certificate of Kintali's entire manuscript.

## Dependency map

Kintali §§2–4 construct short public transcripts from block-omitting local views using finite-field algebra and matching identities. Lemma 5.1 is the standalone algorithmic hinge: for T=2^t blocks of L bits, shared index λ of b bits, and arbitrary ring-valued factors Y_i(x_{-i},λ) over Z/MZ, compute all values of

    S(x) = Σ_λ ∏_{i=1}^T Y_i(x_{-i},λ)

in 2^(TL) poly(TL,log M) deterministic multitape time under L ≥ 2^16 T^11 b (b≥1, M≥2).

Thm 6.1 claims exact #SAT time 2^(n−floor(sqrt(n))) poly(n) for fixed polynomial sizes and logarithmic depth, including constant-depth majority circuits. §§7–8 use easy witnesses and checked accepting computation traces; §9 establishes a computable parameter-dependent cutoff and delayed diagonalization at an increasing subexponential time scale. Pei instead encodes individual wire residual squares into block-omitting factors and certifies both the arithmetic computation and uniform tape access schedule. These are two architectures for obtaining the same lower-bound endpoint.

## Mechanism extraction: diagonal synchronization with exact residual subtraction

The algorithmic innovation to study is not ordinary subset convolution. Given missing-coordinate observations, encode the shared hidden index using selector masks W_λ. Couple the two halves of the product by a disjoint-union convolution. Admissibility eliminates different λ values; a residual remains when selector *copies* differ even though λ agrees. Subtract that residual with an independent recursive call, using distinct suffix swaps so that the paired factors still omit common coordinates. The recursive problem therefore keeps its defining information restriction. The sum of child output sizes is five times the parent output size, and after log₂T levels the aggregate overhead is polynomial in T. Ranked Möbius transforms are the established primitive ([Björklund et al. 2007](https://doi.org/10.1145/1250790.1250801)); the combination of diagonalization and recursion is the interesting transfer operator.

In NIGHTFALL terms (cf. [unification checkpoint](../FLAGSHIP_UNIFICATION_20261223.md)): the views are quotient maps; products are algebra closure; selector masks implement compatible synchronization; the residual is an exact obstruction to factorwise composition; the retained omissions control the resource filtration. The Pei wire-residual construction makes the distinction between **existence of a valid witness, exact verification of that witness, and total computational cost** unusually concrete. Crucially a modular sum of squares needs a modulus greater than the full integer sum, or a false certificate can vanish modulo the modulus. Do not infer a generic polynomial-time verifier, a tensor law for all recoverability subspaces, or an unconditional transfer of this algorithm to arbitrary observation architectures.

## Bounded independent check of selector identity

Reduced fixture: two index values with W_0=0011, W_1=1100; four admissible selectors {0101,1001,0110,1010}. For arbitrary arrays F(C,λ),G(C,λ), form A(U)=Σ_{λ,C:C∩Wλ=U}F(C,λ) and B(V)=Σ_{λ,C:C\Wλ=V}G(C,λ). Compute ranked zeta transform, multiply rank polynomials, invert, and read rank |C| at C. Compare to directly enumerated target plus off-diagonal selector correction. Evaluated 1,024 seeded cases, 4,096 output identities across moduli 2, 6, 17, 256: zero corrected mismatches; omitting the correction failed on 3,298 outputs. Test below is a finite algebraic calibration, **not** a replay of the asymptotic recursion, the omission geometry, #SAT theorem or time hierarchy.

```js
let seed=0x4e455850;
const next=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed};
const W=[3,12], Cs=[5,9,6,10], N=16;
const cnt=i=>i.toString(2).replace(/0/g,"").length;
let cases=0, outputs=0, badWithoutCorrection=0, mismatches=0;
for(const mod of [2,6,17,256])for(let z=0;z<256;z++){
 const F=Cs.map(()=>[next()>>>16,next()>>>16].map(x=>x%mod));
 const G=Cs.map(()=>[next()>>>16,next()>>>16].map(x=>x%mod));
 const A=Array(N).fill(0), B=Array(N).fill(0);
 for(let i=0;i<4;i++)for(let j=0;j<2;j++){
  A[Cs[i]&W[j]]=(A[Cs[i]&W[j]]+F[i][j])%mod;
  B[Cs[i]&(15^W[j])]=(B[Cs[i]&(15^W[j])]+G[i][j])%mod;
 }
 const ranked=a=>Array.from({length:5},(_,k)=>a.map((v,i)=>cnt(i)===k?v:0));
 const ah=ranked(A),bh=ranked(B);
 for(let b=0;b<4;b++)for(let x=0;x<N;x++)if(x&(1<<b))for(let k=0;k<=4;k++){
  ah[k][x]=(ah[k][x]+ah[k][x^(1<<b)])%mod;
  bh[k][x]=(bh[k][x]+bh[k][x^(1<<b)])%mod;
 }
 const H=Array.from({length:5},(_,k)=>Array.from({length:N},(_,x)=>
  Array.from({length:k+1},(_,v)=>ah[v][x]*bh[k-v][x]).reduce((a,b)=>a+b,0)%mod));
 for(let b=0;b<4;b++)for(let x=0;x<N;x++)if(x&(1<<b))for(let k=0;k<=4;k++)
  H[k][x]=(H[k][x]-H[k][x^(1<<b)]+mod)%mod;
 for(let i=0;i<4;i++){
  let c=Cs[i],q=0,expected=0;
  for(let j=0;j<2;j++){
   expected=(expected+F[i][j]*G[i][j])%mod;
   for(let a=0;a<4;a++)for(let b=0;b<4;b++)
    if(a!==b&&(Cs[a]&W[j])===(c&W[j])&&(Cs[b]&(15^W[j]))===(c&(15^W[j])))
     q=(q+F[a][j]*G[b][j])%mod;
  }
  let h=H[cnt(c)][c];
  if(h!==expected)badWithoutCorrection++;
  if((h-q+mod)%mod!==expected)mismatches++;
  outputs++;
 }
 cases++;
}
console.log({cases,outputs,badWithoutCorrection,mismatches});
```

## Next research step

For a finite certification problem with an explicit product of block-omitting factors and a common latent index, isolate exactly the shared-index collision relation and compare naïve contraction, ranked convolution, and corrected contraction. Establish first that correction factors preserve the common omission sets, including after every recursion, and count total output sizes and actual data movement. Stop if the missing-coordinate invariant fails. This is a proposed transfer, not a new theorem. The immediate next verification task on the external proof is receipt-first inspection of Pei's exact compiler/semantics and machine-time definitions. No existing NIGHTFALL proof or publication status changes.
