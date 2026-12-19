# Polynomial arithmetic observation — external ingestion v1.0

Date: 2026-12-08 (US Central). Scope: the two MathOverflow problems supplied by the owner, compared to Branch to Find, Magic to Hide (Devin J. Wright; Claude-assisted manuscript supplied in the research conversation). This is an external evidence and transfer checkpoint, not a new arithmetic theorem or a proof receipt.

## Primary problem statements and verified bibliography

- [MO 21003](https://mathoverflow.net/questions/21003/polynomial-bijection-from-mathbb-q-times-mathbb-q-to-mathbb-q): Z.H., 2010-04-11. Does a polynomial with rational coefficients induce a bijection Q² → Q?
- [MO 9731](https://mathoverflow.net/questions/9731/polynomial-representing-all-nonnegative-integers): Bjorn Poonen, 2009-12-25. Does a rational-coefficient polynomial have exact image F(Z²)=Z_{≥0}? Distinguish representing every nonnegative integer from having no unwanted outputs.
- [Poonen, 0902.3961](https://arxiv.org/abs/0902.3961), Acta Arith. 145 (2010), 123–127: existence of a polynomial injection k² → k conditional on Bombieri–Lang for general-type surfaces over number fields.
- [Tao, 2019](https://terrytao.wordpress.com/2019/06/08/ruling-out-polynomial-bijections-over-the-rationals-via-bombieri-lang/): collaborative strategy to rule out bijections. [Bresciani, 2101.01090v3](https://arxiv.org/abs/2101.01090v3), AJM 147 (2025), 779–794, DOI 10.1353/ajm.2025.a961346: conditional nonexistence under weak Bombieri–Lang via generalized Hilbert irreducibility; credits the collaboration.
- [Rawson, 2403.09440v1](https://arxiv.org/abs/2403.09440v1), 2024: conditional nonexistence of F(Z²)=Z_{≥0} under Vojta, by constructing log-general-type open surfaces with dense integral points.
- [Xiao–Yamagishi, 2307.05712v2](https://arxiv.org/abs/2307.05712v2): unconditional quartic nonexistence; [Xiao, 2310.20021v1](https://arxiv.org/abs/2310.20021v1): unconditional sextic nonexistence as stated in preprint. The abstract/statement is verified, not independently re-proved. [2026 TCS article](https://doi.org/10.1016/j.tcs.2026.116158): injective polynomial maps on restricted subrings of Q, not a solution on all Q.

## Same-day priority correction: Alpöge announcement

The refreshed MO 21003 discussion links [Alpöge’s 41 Lean files described, draft 0.5 dated 7 Dec 2026](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/), covering [the primary statements-only archive](https://alpo.ge/statements_only.tar.gz). Items 36–38 are especially relevant. Source reports 41 files ending in sorry; the notes are translations and explicitly not proof validation. The source archive itself was not downloaded or independently compiled in this ingestion.

- Item 36, FueterPolyaExplicit.lean: claimed injection (x,y) ↦ x^n+3y^n for all odd n beyond an explicit enormous threshold.
- Item 37, FueterPolyaConjecture.lean: (b) claimed nonexistence of F(Z²)=N₀; (d) claimed nonexistence of polynomial bijections Q²→Q. Also claims the full Fueter–Pólya classification on N₀² and nonexistence of a polynomial bijection Z²→Z.
- Item 38, PolynomialValues.lean: claimed O_F(N/sqrt(log N)) distinct values in [-N,N] for every rational bivariate polynomial bounded below on Z². This would imply item 37(b).
- Item 35, FourTermEquation.lean: proposed effective height bound for diagonal surfaces; notes explicitly warn its bound does not directly explain item 36's threshold.

Status: **announced, unproved publicly in sources checked**, not Lean-certified. Both owner-supplied questions now have direct announced negative answers. Earlier conditional literature remains the verified theorem baseline. Do not claim a first resolution or infer an unpublished proof mechanism from internal names. Credit Alpöge and collaborator; reported use of Claude is not authorship of our internal manuscript.

## Comparison to internal manuscript

Source: Branch to Find, Magic to Hide, abstract, §5 Theorems 5.1–5.2 and Theorems B–E in introductory summary (owner-provided PDF; not a frozen repository version identified here). Its continuous-reader result identifies exact fixed/continuous-adaptive observation cost with embedding dimension; arbitrary branching costs k or k+1 on compact metric spaces of covering dimension k. The upper bound reads k fixed continuous functions then selects a continuous separator on the residual zero-dimensional compact fiber. On compact polyhedra the last choice is from k+1 linear functionals. The classical and quantum results separate storage, retrieval and application. No external arithmetic theorem follows merely from these statements.

The common representation is a restricted observation map P with fiber P^{-1}(t)∩S. Separate:
1. exact identification: every fiber has at most one admissible point;
2. coverage: every required output has a nonempty fiber;
3. robust retrieval: inverse or decoding modulus in a specified metric;
4. resource class: continuous adaptive, discontinuously branching, globally polynomial, arithmetic height bounded.

Q² is not compact and has covering dimension zero as a metrizable space; its real ambient space has dimension two. A positive-dimensional real level curve need not yield a second rational point. Thus neither real dimension nor continuous-reader lower bounds resolve the rational collision question. The integer image condition likewise cannot be replaced by real surjectivity or a finite residue test. The quantum phase-observation half has only a shared fiber viewpoint here, not a demonstrated mathematical implication.

## Elementary transfer, author-side proof

If P∈Q[x,y] is injective on Q² and a∈Q² is a regular point (gradient nonzero), its inverse on P(Q²) is discontinuous at P(a), for Euclidean subspace metrics. By the implicit function theorem there is a different real b in the level curve through a. Choose rational b_j→b; continuity yields P(b_j)→P(a), but injectivity implies their decoded inputs are b_j, which do not approach a. This is a standard elementary argument; no independent review or priority claim. Nonconstant P has rational regular points, so globally continuous inverse is impossible even when exact arithmetic injectivity is granted. It does not exclude an arbitrary set-theoretic inverse.

Stronger operational formulation: choose a compact box containing a and b in its interior; for any positive output tolerance there are rational inputs in the box separated by at least ||a-b||/2 whose readings differ by less than that tolerance. A decoder from an adversarially perturbed real scalar reading then has worst-case reconstruction error at least ||a-b||/4 on that box. This bound uses overlapping error intervals and the triangle inequality. It does not require injectivity, and does not preclude exact rational decoding at infinite precision. No finite-height uniform conclusion is claimed without specifying the height budget.

## Discovery graph delta and next test

Problem → representation → mechanism → operator → certificate → limitation → transfer:
- MO21003 → off-diagonal collision variety P(x,y)=P(u,v) → rational-point sparsity → general-type/Hilbert irreducibility → conditional Poonen/Bresciani statements → open proof gates on new announcement → restricted observation classes.
- MO9731 → exact lattice image / power pullbacks z^n=P(x,y) → arithmetic scarcity and height geometry → log-general-type integral-point obstruction → Rawson conditional / quartic and sextic statements → arbitrary degree not independently resolved → coverage as a distinct task from reconstruction.
- Internal continuous-reader theorem → residual fiber → regular level curve → rational approximation → elementary discontinuity argument above → no rational collision implication → robust vs exact arithmetic retrieval.
- Alpöge 36–38 → stated injectivity / no bijection / image growth → mechanism not yet available → recover actual proofs and semantic match before any promotion.

Next decisive experiment: distinguish the proper/coercive case from the noncoercive case. If P has even degree d>2 and strictly positive leading homogeneous form on the unit circle, compactness gives P(x)≥c||x||^d-C. Consequently the number of integer inputs mapping into [0,N] is O_P((N+1)^{2/d}), so the image cannot contain every nonnegative integer. This elementary subcase identifies degenerate directions at infinity as the residual bottleneck, not a new all-degree result. Test a candidate reduction on P(x,y)=(x-y²)²+y² (noncoercive in leading form, yet proper as a real map); do not use the naive degree-based bound when leading form vanishes. A second control is x²+y², where input count is O(N) and the classical sum-of-two-squares obstruction requires arithmetic information. Independent audit: check each positivity/height assumption, exact problem quantifiers, source version, and false transfer controls. Stop until proofs or a demonstrable new residual mechanism are available.

Evidence level: primary MO text and arXiv abstracts inspected, plus dated secondary transcription of the new Lean announcement; full external proof texts and archive not independently audited. No Lean run or new discovery count. Preserve these source links and status in subsequent revisions.

## Dated source-status update — 18 December 2026

The previous announcement/conditional-literature status above is retained as a historical checkpoint, not the current state of the external proof record. MIT's [independent verification of the original Alpöge–Anonymous–Claude corpus](https://math.mit.edu/~drew/alpoge-anon-claude/) reports successful proof checks of the 41 original statements. Luke Sernau's subsequent [unified readable rewrite at `6b1a33c`](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) provides direct Mathlib-facing interfaces in `src/Theorems/PolynomialMaps.lean`, including the two negative image/bijection results and explicit injectivity. NIGHTFALL's [new ingestion](../../external-ingestions/2026-12-18_ABC_LEAN.md) checks the 287-target source interface (not an independent kernel replay of this rewrite). In particular the [uniform power-sum separation / root-of-unity quotient note](../abc-lean-20261218/README.md) now gives a conditional route to arbitrary-arity weighted polynomial injection and the existing number-field coefficient classification. The earlier observation-inverse instability argument remains separate. No priority claim or active proof-passport upgrade.
