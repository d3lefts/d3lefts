# Arithmetic tensor geometry: independent guide intake and finite cut-rank extension

**Date:** 2027-01-02 · NIGHTFALL Research · Source intake, new written proof, independent exact finite regression; not yet Lean-certified or priority-cleared.

## 1. Source and scope

- Independent guide: https://arithmetictensorgeometry.org/
- Formal proof map: https://arithmetictensorgeometry.org/wiki/formal-proofs
- Dependency map: https://arithmetictensorgeometry.org/dependencies
- Two-error theorem: https://arithmetictensorgeometry.org/wiki/two-error-bound
- Cut-rank theorem: https://arithmetictensorgeometry.org/wiki/rank-bound
- Simultaneous comparison: https://arithmetictensorgeometry.org/wiki/simultaneous-comparison
- Spectral-height inequality: https://arithmetictensorgeometry.org/wiki/spectral-height-inequality
- Primary paper, fixed revision, §2, p.6: https://cdn.jsdelivr.net/gh/openai/math@0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=6
- Native finite-robust formal statement: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Spec.lean
- Native global price statement: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean

This is a third-party explanatory guide, not an official OpenAI announcement or peer-reviewed validation. It complements the existing Dec 21 ATG, Dec 29 GLN and Dec 31 arithmetic tensor curve intakes. The guide connects the shared-index tensor price formalism, the two-error theorem, crossing and simultaneous comparison to the earlier number-theoretic implications and to the later arithmetic tensor curve. Its dependency diagram is an exposition map, not evidence of exact Lean proof-value dependency. The December 31 curve's formal chain reportedly re-establishes extended RH without the older crossing/two-error chain; an improvement to the latter cannot automatically be claimed to shorten the newer proof.

## 2. Verification and research boundaries

The guide distinguishes theorem-statement correspondence, checking exported proof terms and mathematical interpretation. It reports independent checks by Andrew Sutherland on several earlier major endpoints; the full BSD proof initially exceeded available resources in Lean's kernel, with other checkers accepting it, and subsequent independent corrective patches reportedly retaining the statement and completing checks. It reports John Harrison's Claude-assisted HOL Light replication of ERH, abc, Beal and tensor machinery: an independently implemented foundation is relevant but does not establish every new curve result. The guide describes later Hecke/cuspidal RH, generalized Ramanujan, global Langlands, strong Artin, Hasse–Weil and Bloch–Kato order claims; the existence of these statements is distinct from replaying them independently.

The Jan 1 news includes Rubinstein's structural exposition of the anonymous Lean library (not independently compiled by its authors), Ueda's three conditional routes to Tate's odd-prime p-divisible group question, and finite shared-entanglement versus pair-edge comparisons. These are separate contributions; no independent priority or correctness verdict is inferred from the guide.

The most actionable explicit gaps: finite quantitative form of the two-error bound, Hodge filtration comparison, infinite-dimensional Hilbert prices, and the many-mark spectral-height inequality (the guide identifies a native one-mark/one-band formal version). Multi-band extensions must control cross terms, not assume additivity. Shared local price functionals simultaneously valid for all fields/targets require uniformity beyond a proof that picks functionals individually.

## 3. NIGHTFALL bridge: exact finite lattice rank

The primary manuscript's Theorem 2.1 is a cut-rank estimate for product shared-label targets, using a real dyadic approximant Z, a divisible error G and ordinary error E. The manuscript explicitly uses b≥0, q≥1, Z in 2^(-b)Z and G in 2^q Z; the ordinary relative Frobenius error is at most ε. Its proof first bounds rank(Z+G), then bounds rank(Z) with a logarithmic loss. The following distinct direct proof improves the small-lattice-error regime, and gives an exact answer for integer approximants.

**Theorem.** Let a cut flattening Y consist, after deleting zero rows/columns and permuting indices, of r equal all-ones blocks of dimensions a×c on the block diagonal (r,a,c positive integers). Suppose Y=Z+G+E, Z entrywise in 2^(-b)Z, G entrywise in MZ for an integer M≥2, b≥0 an integer, and ||E||_F≤ε||Y||_F, ε≥0. Then

    rank_R(Z) ≥ max(0, r − floor(4^b ε² r)).

The same estimate holds for rank over Q, since Z is rational. If b=0, the bound is sharp for all ε. It strictly improves the manuscript's real-valued rank estimate in the integer approximation regime for ε>0 where its logarithmic penalty is nonzero; integer-rounded bounds can coincide. For dyadic approximants combine this estimate with the older bound, taking the larger.

**Proof.** For a product of shared-label copy tensors, each crossing-label assignment indexes one of r blocks, row-side and column-side free assignments give a and c copies of each indexed row and column; inconsistent assignments yield zero rows or columns. Thus each cell of the nonzero flattening belongs to exactly one of ac disjoint r×r identity-shaped submatrices, obtained by choosing the same internal row and column position in each block. Their squared ordinary errors sum to at most ε²rac. One such identity minor therefore has squared error ≤ε²r. Because Y and G are integral and Z is dyadic, every nonzero entry of E has magnitude ≥2^(-b). Thus the selected minor has at most floor(4^b ε²r) nonzero error entries. Delete all rows containing one, and the corresponding columns; at most that many deletions are required. On the surviving principal minor, Z=I−G is integral and congruent to I modulo M. Its determinant is 1 modulo M and cannot vanish. This proves the stated rank bound. If floor(4^b ε²r)≥r the trivial rank bound suffices. Neither primal approximation optimization nor asymptotics is required.

**Sharpness, b=0.** Let k=min(r,floor(ε²r)); delete k entire crossing blocks from Y to obtain Z, set G=0 and E equal to the deleted blocks. Then rank(Z)=r−k and squared relative error k/r. Consequently the integer-case minimum rank is exactly max(0,r−floor(ε²r)), for every M≥2. M=1 is excluded necessarily: Z=0, G=Y and E=0 suffice for rank zero.

**Dyadic witnesses.** If M=2^q, b≥q≥1, a two-block identity can be replaced by

    Z = [[1,2^(-b)],[2^b,1]],
    G = [[0,0],[-2^b,0]],
    E = [[0,-2^(-b)],[0,0]].

Z has rank one, G is divisible by M, and E has squared norm 4^(-b). Direct-summing k of these with remaining identity blocks and replacing each scalar entry by a constant a×c block attains rank r−k at ε²=k4^(-b)/r whenever 2k≤r. This certifies a family of sharp dyadic cases, not the full dyadic optimization law.

**Independent exact regression.** Enumerated all Z entries from {-1,0,1,2} for r=2, (a,c) in {(1,1),(1,2),(2,1)}, M in {2,3,4,5}. For each matrix, minimized squared E exactly by nearest multiples of M entrywise, determined rank from nonzero entries and exact 2×2 minors, and compared with the theorem. 525,312 matrices; zero failures. This is regression evidence, not a substitute for the proof.

## 4. Scope and follow-up

The integer-case statement gives an exact finite optimal rank cost, with a directly checkable minor witness and a matching construction. It uses NIGHTFALL's recurring principle of reducing a numerical recovery condition to an integral divisibility obstruction. It is narrower than the full two-error price theorem and is not a proof of the latter or of another RH endpoint.

The native RobustPrice.obstruction statement is eventual and restricted to wire/triple products; the manuscript's finite theorem covers planar shared-index products and explicit Frobenius parameters. The new cut-rank result should be formalized first as a finite matrix lemma over integers and dyadic rationals, then mapped to the actual shared-index flattening and compared with the original theorem. Only after that should one attempt to propagate the strengthened rank bound through price and diameter constants. NIGHTFALL's exact GLN linear dictionary pricing, finite-place divisor recovery and 4/7 transference can supply local recovery components, but do not by themselves establish a nonlinear tensor spectral price theorem or a uniform all-fields price law.

Global novelty, native Lean proof, independent external review, and applicability to the newer arithmetic tensor curve remain unestablished. No upstream submission was made.

### Concrete downstream consumers and external comparisons

The manuscript's Theorem 2.1 gives the lower estimate
(1−ε²)r [q−log₂(1+ε/√(1−ε²))]/(q+b). For example, r=10, b=0, q=1, ε=2/5 gives only rank≥5 after rounding, while the exact lattice theorem forces rank≥9, attained by deleting one crossing block. Theorem 16.5 and Corollary 16.8 explicitly use Theorem 2.1 for archimedean and finite-place transfer across a single cut. Improvements to their asymptotic thresholds are not yet demonstrated.

- [Harrison HOL Light ATG](https://github.com/hol-light-family/ATG): separate logic and kernel port, not a mathematically unrelated proof.
- [Mehta OpenAIproofs](https://github.com/b-mehta/OpenAIproofs): a trimmed proof dependency cone is practical precedent for proof compression, not a new arithmetic theorem.
- [Eto modular-spectrum study](https://hexagonmath.org/2612.12174): nonlinear quantum functionals and modular comparison in special cases; relevant to price axioms, including the [admissibility condition](https://arithmetictensorgeometry.org/wiki/admissible-price).
- [Liu Hecke-character paper](https://hexagonmath.org/2612.13313): conditional application of the two-error theorem.
- [Latest curve guide](https://github.com/openai/math/blob/main/preprints/The-arithmetic-tensor-curve-December-30-2026/guide/guide.pdf): prime-orbit and harmonic-frequency interpretation.
- [NIGHTFALL native Dedekind prime contrast](https://github.com/d3lefts/d3lefts/blob/f10a8049677071f9ea2712f3d6eff9c0954a1c6f/research/nightfall/openai-math-one-cycle-20270101/NATIVE_DEDEKIND_PRIME_CONTRAST.md): strong certified arithmetic endpoint; the complete analytic explicit-formula and filter linkage is separate.

For avoidance of doubt, integrated log-cut rank cannot simply be substituted for an admissible spectral price: the direct-sum axiom needs separate proof. The exact rank theorem is valuable as a finite subtheorem in its own right.
