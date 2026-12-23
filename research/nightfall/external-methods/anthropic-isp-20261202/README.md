# External Anthropic invariant-subspace intake — 2026-12-02
Credit Claude (Anthropic); not NIGHTFALL discovery. Pinned repository https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces ; README blob 471d1819e34e3f618c354a8e97b75da693e6e86b directly inspected in reconciliation. PDF Git blob 116efa0415965f21bc85cb44aac4c4c189aafd74; earlier matching-title paper inspected, not byte-matched to pinned PDF. Upstream reports contraction on complex ell^2 without nontrivial closed invariant subspace and Lean proof. No NIGHTFALL replay or independent validation.
Reusable mechanism: finite cyclic nilpotent blocks, truncated multiplier cancellation product(1-u_j z)=1 mod z^d, S near t tensor identity with S^d=epsilon y, Reach/Split to preserve separation and independently act at endpoints, summable stage-dependent perturbation budget for infinite witness preservation. See Minimal/Blocks.lean, Lemma1.lean, Lemma2Setup.lean, Lemma2Reach.lean, Lemma2Split.lean, Tower.lean, Construction.lean, Limit.lean. README distinguishes manuscript norm-limit extensions and formal nested orthonormal embeddings; DEVIATIONS.md. Reported Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, endpoints onL2, not_ISP, hilbert_space_form; ordinary axiom and second-kernel comparator reports are upstream.
Elementary scoped transfer: if contractions S,X satisfy ||S-X||<=tau, X is block diagonal, v,w unit in different blocks, polynomial q=sum a_k z^k, then |<q(S)v,w>|<=tau sum k|a_k|. Telescoping S^k-X^k bounds norm by k tau; q(X) pairing vanishes. Separation alpha requires coefficient budget >=alpha/tau. No quantum-query or common-information lower bound without reduction. Hypothesis-gated research operator: identify paid coefficients and weakly coupled blocks, test two-block negative controls, preserve margins with summable error; no novelty claim.

## v1.1 — Mechanism transfer (2026-12-02)

**Scope:** external-methods ingestion, not a new NIGHTFALL theorem or independent validation of the external theorem. Retain upstream certification as source-reported; local Lean compilation is neither required nor planned for this intake.

### Mechanism and limits

- **Algebraic cancellation / reachability:** cyclic nilpotent blocks and truncated multiplier identities preserve the target algebra while adding a weak coupling. The polynomial ideal used in the binary construction is `t² C[t]`. Reach establishes a uniform positive separation margin; Split assembles independently prescribed endpoint actions with controlled error (paper estimate 24 L(t) tau). The coupling is load-bearing; finite-dimensional complex operators themselves cannot be invariant-subspace counterexamples.
- **Binary selector:** the paper's signed selectors `W± = (y² ± Sy)/2` approximate the intended blockwise action. This motivates a conditional multiway selector, not a claimed generalization of the upstream theorem.
- **Margin custody:** at each stage store the actual witness polynomial, its coefficient-weighted Lipschitz bound, the separation margin, and the remaining perturbation allowance. Require the accumulated future error to remain strictly below that margin. Strong convergence of uniformly bounded operators implies strong convergence of each fixed polynomial, but quantitative norm estimates require the corresponding norm-control hypotheses.
- **Formalization lineage:** upstream DEVIATIONS.md documents a reduced cancellation threshold with r = floor((d−1)/2), nu >= r tau^(-2r), a compactness/open-cover replacement for the Reach minimum argument, a pointwise quadratic minorant replacing fiber counting, and a factor-two strong-limit error allowance. These are upstream design choices, not local certificates. Credit the manuscript's acknowledged earlier OpenAI hyperinvariant construction and Xie's mechanism extraction; do not equate hyperinvariant and invariant subspaces.

### Elementary transfer candidate: roots-of-unity multiplexing

For m >= 1, choose the m distinct complex m-th roots of unity lambda_j. Define

    P_j(z) = (1/m) sum_{k=1}^m (z/lambda_j)^k.

A finite geometric sum proves P_j(0)=0 and P_j(lambda_i)=delta_ij. The coefficient absolute sum is 1, and the degree-weighted absolute sum is (m+1)/2. This is classical Fourier interpolation, not a novelty claim.

Let a Hilbert space have orthogonal blocks H_0,...,H_m. Suppose contractions X,Y preserve these blocks, with Y=0 on H_0 and Y=lambda_i X on H_i. With c_jk=lambda_j^(-k)/m, set

    W_j(A,B) = sum_{k=1}^m c_jk A^(m-k) B^k.

Then W_j(X,Y)=X^m E_j, where E_j is the orthogonal projection onto H_j. Indeed each monomial on H_i becomes lambda_i^k X^m; the zero block contributes zero. If A,B are also contractions and max(||A-X||,||B-Y||)<=tau, a telescoping product estimate gives

    ||W_j(A,B)-X^m E_j|| <= m tau.

No commutation of perturbed A,B is assumed. A general distinct nonzero tag set instead admits Lagrange interpolation with a zero at the background tag; coefficient growth must be accounted for. The roots-of-unity choice is a well-conditioned special case over complex scalars. This does not establish the required polynomial ideal membership in an arbitrary generated algebra, a real-scalar version, a query implementation, or a common-information bound. X^m may vanish on a nilpotent block; nonvanishing and useful target action must be checked separately.

### Cheapest decisive experiment and adversarial controls

- Objective: determine whether multiplexing can preserve useful endpoint witnesses at a fixed degree/coefficient budget in a NIGHTFALL-specific access model.
- Prediction: roots-of-unity tags yield exact selection with coefficient absolute sum 1 and perturbation cost at most m tau; however, coefficient control alone cannot prevent loss of signal through X^m.
- Start with m=2 and m=4 (Gaussian-rational tags), small rational complex block matrices, a background block, and noncommuting rational perturbations. Test exact block identities and use exact Frobenius-norm upper bounds for perturbation/error, or certified operator-norm bounds. Include X^m=0, coincident tags, noncontraction and excessive-error controls.
- Independent audit design: construct target block projections directly; compare to ordered polynomial evaluation using separately implemented exact matrix arithmetic. Check coefficient sum and degree budget separately. No audit or experiment has yet been run for this transfer.
- Stop after the first decisive model mismatch or after establishing a valid access-model reduction; do not infer a lower bound from analogy.

### Discovery graph links

1. Generation–Extraction / finite task certificates: test whether an explicit oracle reduction charges the polynomial coefficient/degree budget; without that reduction, operator reachability does not imply extraction or simulation efficiency.
2. Product observability: test certificate-preserving refinement only with a proven quantitative continuity estimate and uniform margin; do not treat a finite bound as an unconditional infinite-product result.
3. Thesis / architecture of knowing: separate representability, separation, and paid access as three distinct capacities. The elementary two-block coefficient obstruction already recorded above is a useful negative control.

**Provenance:** [pinned paper](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.pdf), [matching-title mirror](https://hexagonmath.org/pdf/2612.00240v1), [pinned deviations](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/DEVIATIONS.md). The mirror and deviation ledger were inspected in the earlier intake; PDF byte identity was not independently established. The elementary derivations here are author-side observations with no independent review or prior-art clearance. No original claim registry, manuscript, compiler configuration or upstream theorem status is changed.
