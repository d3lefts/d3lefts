# NIGHTFALL — Continuity, topology, and precision in adaptive squared-linear retrieval

**Version:** 1.0 (2026-11-17). **Status:** rigorous mathematical arguments presented here; external topology invoked from established literature; **not Lean-certified, not independently reviewed, novelty unresolved**. All quantitative checks used Python's exact rational/integer arithmetic.

## Contract

- **Objective:** Determine which regularity and precision constraints prevent the `n+1` exact adaptive queries of the infinite-field terminal theorem over `R`.
- **Model:** Deterministic measurements `q_a(x)=(sum_i a_i x_i)^2`; real `x in R^n`, recovery modulo `x~ -x`; a row policy may depend on previous observed readings. Continuity means Euclidean continuity of the row as a function of its preceding output history, restricted to reachable histories if sufficient to make the transcript continuous. Noise is additive to each **squared reading** and is also fed back into subsequent row selection.
- **Baseline:** `A(n)=n+1`, `F(n)=2n-1` over any infinite field of characteristic !=2 in `d3lefts/d3lefts`, `InfiniteFieldTerminal.lean`, as reported in merged PR 695. The local material inspected on 2026-11-17 has blob SHA `ef10e69c79c0e6af109236a6dc90c163a2845bca`. The legal adaptive policy is constructed in `InfiniteFieldLegalUpper.lean` and the signed-code logic in `InfiniteFieldSignedStep.lean`.
- **Strongest prior result checked:** Massey (1959), *On the imbeddability of the real projective spaces in Euclidean space*, introduction (c), invoking Thom/Stiefel: if `2^(k-1) <= d < 2^k`, then `RP^d` does **not** embed **topologically** in `R^(2^k-1)`. Standalone original PDF: https://msp.org/pjm/1959/9-3/pjm-v9-n3-p17-s.pdf , p. 783. Also compared with Davis's *Embeddings of Real Projective Spaces*, table RP^8 not in R^15, does embed in R^16, https://citeseerx.ist.psu.edu/document?doi=0f0db11d8e07239f2929754078fd3a9fd756326e&repid=rep1&type=pdf . Phase retrieval prior art: Wang–Xu (2019), generalized phase retrieval and projective embedding methods; Charikar–Wu–Ye (2020), adaptive discrete phase retrieval with bit precision.
- **Novelty threshold:** new model-specific, sharp tradeoff beyond established topological and information-theoretic bounds, with a head-to-head prior-art comparison and a matching construction. Not reached.
- **Significance threshold:** sharp regularity-vs-query or noise-vs-query frontier, not just a rephrasing of projective-space nonembedding. Not reached.
- **Checker:** `checker.py` (integer/Fraction only). It cannot certify IVT, arbitrary policies, or projective topology.
- **Audit plan:** independent proof of quotient continuity and re-check of the precise topological premise; adversarial check of endpoint sign collisions; challenge noisy-feedback quantization logic for arbitrary adaptive rows; Lean kernel formalization of elementary continuity obstruction followed by a named topological premise/independent proof.
- **Budget/stop rule:** settle three logically distinct bounds (topological, coordinate-first continuous row, noisy-feedback precision). Stop before any novelty, Lean, or publication claim without corresponding audits. Cheapest decisive experiment: `n=3` exact endpoint/sign collision check and `n=9` exact finite-hypercube packing check.

## Theorem T1 — A topological lower bound for continuous causal policies

**Statement.** Let `n>=2`, `m>=1`, and let `P_j: R^(j-1)->R^n` be continuous for `j=1,...,m`. Define the causal transcript on the unit sphere by

`Y_0(x)=()` and `Y_j(x)=(Y_(j-1)(x), (P_j(Y_(j-1)(x)) . x)^2)`.

If `Y_m(x)=Y_m(y)` implies `x=y` or `x=-y` for all unit vectors `x,y`, then `RP^(n-1)` topologically embeds into `R^m`. Therefore `m` is at least the *topological* Euclidean embedding dimension of `RP^(n-1)`.

In particular for every integer `r>=2` and `n=2^r+1`,

`m >= 2^(r+1)=2n-2`.

Thus for `n=9`, a continuous causal squared-linear protocol needs **at least 16 readings**. The unrestricted exact adaptive optimum is 10, while 17 fixed readings suffice and are necessary. Along the family `n=2^r+1`, continuous policies can save **at most one reading** relative to optimal fixed designs.

**Proof.** Inductively `Y_j` is continuous because dot products, squaring, and each `P_j` are continuous. Also `Y_j(-x)=Y_j(x)` by induction, since opposite signals yield identical earlier transcripts, the same chosen row, and equal squares. Hence `Y_m` factors through the antipodal quotient `S^(n-1)/± = RP^(n-1)` as a continuous map `F`. The recovery hypothesis means `F` is injective. Since real projective space is compact and `R^m` Hausdorff, `F` is a topological embedding. Massey's pre-existing nonembedding theorem states that `RP^(2^r)` does not embed topologically in `R^(2^(r+1)-1)`. The claimed `m>=2^(r+1)` follows because any lower-dimensional Euclidean space embeds in this one. **QED conditional only on the explicitly cited classical topological nonembedding theorem.**

**Scope and caveats.** No such lower bound holds for arbitrary discontinuous policies: the merged Lean source has an `n+1` exact policy. This theorem is about real signals and continuous transcript; it does not apply unchanged over all infinite fields (which may lack the relevant topology), or when only almost-everywhere recovery is required. It is not a sharp characterization of the minimum *continuous squared-linear* query count; `2n-1` is still an upper bound.

## Theorem T2 — Single continuous terminal row cannot finish coordinate-first retrieval when n>=3

**Statement.** Let `n>=3`, and suppose the first `n` readings are exactly the coordinate squares `(x_1^2,...,x_n^2)`. No **continuous** function `a:[0,infinity)^n -> R^n` makes the `n+1` reading transcript

`T(x)=(x_1^2,...,x_n^2, (a(x_1^2,...,x_n^2) . x)^2)`

injective modulo global sign on **all** of `R^n`.

**Proof.** Pick three distinct coordinates `i,j,k`, set all others to zero, and consider square-data `d(t)` arising from the magnitude vector with entries `u_i(t)=t`, `u_j(t)=1-t`, `u_k(t)=1` for `t in [0,1]`. Write `a_l(t)=a_l(d(t))`; these functions are continuous.

For `t=0`, signs of the positive `j,k` entries must be recoverable modulo global sign from one final squared reading. In particular `a_j(0) !=0`: otherwise changing only the sign of `x_j` creates an unresolvable non-global-sign collision while the `k` coordinate stays fixed and nonzero. Similarly at `t=1`, `a_i(1) != 0`.

Define `g(t)=t*abs(a_i(t))-(1-t)*abs(a_j(t))`. By the endpoint facts, `g(0)<0` and `g(1)>0`. By the intermediate value theorem, `g(t*)=0` for some `0<t*<1`. Consequently `abs(t*a_i(t*))=abs((1-t*)*a_j(t*))`. Choose signs on the two active coordinates `i,j` to make their linear contributions cancel; if both coefficients are zero, any sign choice works. Let `x` use these cancelling signs and let `y` flip exactly those two signs, keeping the nonzero `k` coordinate unchanged. Then `x != y`, `x != -y`, all coordinate squares agree, and the terminal linear contributions from `i,j` vanish for both signals while the `k` contribution is unchanged. Hence their full final squared readings agree, contradiction. **QED.**

**Scope.** This says more than the projective-space bound for this *particular coordinate-first architecture* even in dimensions `n=3,4`. It does **not** preclude a different `n+1` scheme with other initial readings when topology permits. It relies on continuity reaching zero-coordinate strata. On a domain where each magnitude is bounded away from zero, the existing root-division policy is continuous and the obstruction does not apply.

## Theorem T3 — Precision budget for coordinate-first plus r adaptive noisy measurements

**Statement.** Fix `n>=2`, `r>=1`, `B>0`. A protocol starts with the `n` coordinate-square measurements (we generously allow these to be exact) and then uses `r` causal, potentially discontinuous, squared-linear measurements `(<a,x>)^2` with `||a||_2 <= B` at **every history, including noisy histories**. Noise affects each of the `r` subsequent squared observations additively, and the policy sees these corrupted readings.

For every positive integer `L` with `L^r < 2^(n-1)`, there are non-antipodal normalized sign vectors `x,y in {±1/sqrt(n)}^n` and two adversarial noise sequences, each with per-reading absolute errors `<= B^2/(2L)`, such that **their entire observed noisy transcripts are identical**. Their projective Euclidean distance is at least `2/sqrt(n)`, so any decoder must incur error `>=1/sqrt(n)` for at least one of these two cases.

Equivalently, if a protocol guarantees *strictly less than* `1/sqrt(n)` projective reconstruction error for every signal in that sign cube under additive noise `|eta|<=epsilon`, it is necessary that

`ceil(B^2/(2*epsilon))^r >= 2^(n-1)` for every `epsilon>0`.

For `n=9`, `r=1`, `B=1`, take `L=255`. Noise as small as `1/510` suffices to force a worst-case reconstruction error of at least `1/3` for some sign vector.

**Proof.** All sign vectors have identical coordinate squares `1/n`. Fix a deterministic quantizer of `[0,B^2]` into `L` equal-length bins, and return the bin midpoint. For each sign vector, run the post-coordinate protocol with feedback consisting of these quantized readings. This specifies a legal adversarial noise sequence because `||x||=1` and `||a||<=B` imply each true squared observation lies in `[0,B^2]`, so the midpoint is within `B^2/(2L)` of it. Even though each new row depends on the preceding midpoint outputs, there are at most `L^r` possible post-coordinate observed strings (leaves of the causal decision tree), while there are `2^(n-1)` antipodal sign classes. If `L^r<2^(n-1)`, two different sign classes have the same observed string, hence the same full noisy transcript. Distinct antipodal sign classes of `n` normalized signs are at projective distance at least `2/sqrt(n)`. By the triangle inequality any common decoded signal is at distance at least `1/sqrt(n)` from at least one. For the necessary condition, take `L=ceil(B^2/(2*epsilon))`. Its midpoint error is at most `epsilon`, so `L^r<2^(n-1)` would contradict strict-accuracy recovery. **QED.**

**Scope and caveats.** This is a deterministic worst-case bound for a **coordinate-first** protocol under bounded **post-coordinate** noisy measurements, including noisy feedback. It is *not* a universal limit for arbitrary phase-retrieval protocols with other initial rows. It supplies a necessary condition, not matching constructions or a sufficient stability guarantee. The argument is a quantization/packing method likely overlapping information-theoretic prior art; novelty is unresolved.

## Exact checker results

`python3 checker.py` (stdlib only) confirms family arithmetic and representative collision examples:
- `(n,unrestricted adaptive,continuous lower,fixed)=(5,6,8,9),(9,10,16,17),(17,18,32,33),(33,34,64,65),(65,66,128,129)`.
- `n=3`: `x=(1/2,-1/2,1)`, `y=(-1/2,1/2,1)` have identical square-coordinate data and identical terminal squared readings with constant row `(1,1,1)`, yet `x != ±y`.
- `n=9`: the explicitly normalized power-of-two sign code has `256` distinct final squared outputs, with minimum gap `8/786429` (exact), much smaller than the universal upper separation bound `1/255`.
- `n=9` quantization: for `r=1,2,3,4`, largest admissible `L` with `L^r<256` is `255,15,6,3`, giving corresponding adversarial-noise thresholds `1/510,1/30,1/12,1/6` for `B=1`.

These checks **do not** provide an independent analytic proof or any Lean kernel certificate. Independently review the proofs, especially the handling of noise feedback and the precise meaning of continuity at zero coordinates.

## Status and next experiment

- **T1:** written mathematical consequence of classical topological nonembedding, not Lean-certified.
- **T2:** written elementary IVT proof, no Lean certificate yet.
- **T3:** written exact decision-tree proof with a finite checker, not independently reviewed or Lean-certified.
- **Best transfer:** an exact adaptive-vs-continuous gap growing linearly along `n=2^r+1` combined with an exponential-per-extra-reading precision budget on a hard sign cube.
- **Next:** port T2 to Lean over the real numbers, beginning with `n=3` and extending by three-coordinate support; isolate T1's projective topology as an explicit imported theorem, **not** an unproved axiom disguised as certification. Then seek a matching construction or counterexample for the continuous-policy minimum (e.g. 16 vs 17 at `n=9`).
