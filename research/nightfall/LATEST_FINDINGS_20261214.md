# December 14 discovery reconciliation — v1

Date: 2026-12-14 (US Central). Scope: research custody, not publication or claim promotion. Directed by Devin Wright; AI-assisted synthesis. Base main: f81011b6e7f07dc9fd1721e0c3bc54b7fe51e7b1. Existing December 12 OpenAI and Mira ingestions (#1375, #1374) are not duplicated. The December 14 Erdős evidence commit is included unchanged.

## 1. External arithmetic corpus: verified statement, separate semantic gate

Primary source: [Andrew Sutherland's verification report](https://math.mit.edu/~drew/alpoge-anon-claude/) (updated 14 December 16:28 UTC), [project 12](https://math.mit.edu/~drew/alpoge-anon-claude/project-12/index.html), and [unofficial mirror](https://github.com/Deicyde/alpoge-dec14). Credit Levent Alpöge, anonymous collaborator, Claude, and Sutherland for verification. No source redistribution authorized by this note; mirror reports no license. MIT reports 41/41 targets accepted by Lean, standard axioms only, some auxiliary checkers reaching resource limits without rejection. For project 12 specifically all checks passed, including fresh whole-closure Lean and lean4lean replay; theorem w532850.w765667 : FourTermEquation.Bound. Lean 4.34.1, Mathlib d13f23b7. This is external verification of the exact published propositions, not verification of NIGHTFALL consequences or of their semantic interpretation.

Statement source recovered from [mirror](https://github.com/Deicyde/alpoge-dec14/blob/main/Arithmetic/project-12/src/Statements/FourTermEquation.lean), Git blob c8fdcb84b61c298ad7946b7bd308f61af00a272c; original MIT raw statement URL could not be fetched in this session. In paraphrase, for a number field F, N >= 7 and N != 8, nonzero coefficients c_i, a four-term zero sum of c_i x_i^N with every two distinct terms having nonzero sum implies N logHeight(x) <= B(F,c), where B is logHeight(c inverse) plus ack(13,28) times the sum of log ideal norms at primes where some coefficient valuation differs from 1, plus ack(13,[F:Q]+29) times (1+log|discriminant F|). The exact definitions in the linked source govern. Semantic audit of Mathlib's projective height and its zero locus remains required.

## 2. Eventual injectivity classification (provisional downstream argument)

Fix a number field K, A={0} union mu(K), D=(A-A) minus {0}, E={0} union D/D. Candidate: for each fixed k in K, for all sufficiently large positive integers n (threshold may depend on K,k), F_n(x,y)=x^n+k y^n on K^2 is injective iff gcd(n,|mu(K)|)=1 and k is outside E. This is not a claim of uniformity in k or a small practical degree.

Proof architecture (author-side, not independently reviewed):
* If gcd(n,|mu(K)|)>1, the first coordinate power is noninjective. If k=0, the second coordinate is invisible. If gcd=1 and k=(a-b)/(c-d) with a,b,c,d in A, c!=d and a!=b, the power map permutes A, giving a distinct collision by taking n-th roots of a,b,c,d in A and swapping the second-coordinate order as necessary.
* For a collision use coefficients (1,-1,k,-k) and coordinates (x,x',y,y'). If the four terms have no cancelling pair, projective height is at most B(K,c)/n. For a fixed field, Northcott finiteness gives a positive gap from zero for nonzero projective height; for n above B/gap, the normalized tuple has entries in A. Then its n-th powers belong to A, yielding k in E unless both differences vanish (which, when gcd=1, implies identical inputs).
* If a pair cancels, the complementary pair cancels too. Within-coordinate cancellations give equal coordinates when gcd=1. Cross-coordinate cancellation with nonzero terms forces k or -k to be an n-th power of an element of K; for fixed nonzero k, n h(r)=h(k) and the fixed-field height gap imply r is torsion for sufficiently large n. Thus k is a root of unity, in E. Cross-coordinate zero pairs either leave another nonzero cross pair or make the entire tuple zero. Audit all zero patterns explicitly.

Finite calculation: Q has six nonzero exceptional ratios (±1/2, ±1, ±2), hence seven including zero. Q(i) has twenty nonzero ratios, hence twenty-one including zero; exact integer-pair enumeration rerun this session. For reproducibility, the following Python 3 standard-library checker is a standalone equivalent of the integer calculation:

```python
from fractions import Fraction as F
for A, expected in [
    ([(0,0),(1,0),(-1,0)], 7),
    ([(0,0),(1,0),(-1,0),(0,1),(0,-1)], 21),
]:
    D = {(a-c,b-d) for a,b in A for c,d in A} - {(0,0)}
    R = {(F(a*c+b*d,c*c+d*d),F(b*c-a*d,c*c+d*d))
         for a,b in D for c,d in D}
    assert len(R | {(F(0),F(0))}) == expected
```

Exact enumeration checks only the exceptional-set cardinality. It does not prove the arithmetic import. A reported stronger rational coefficient-height growth result (log L_n = Theta(n)) lacks a recovered precise definition and proof artifact; retain as a lead, not a theorem. Earlier priority discussion flagged Brox and Alpöge's k=3 case; no absolute priority or dated same-scope clearance established. Historical context: Poonen arXiv:0902.3961, Bresciani arXiv:2101.01090 and MathOverflow 21003/9731. Do not claim novelty until their precise scope and Brox's results are compared directly.

## 3. Finite-to-infinite observation mechanism

The useful transfer is a discrete exceptional alphabet forced by a global height estimate. This is a potential bridge to Knowledge Beyond Enumeration and Branch to Find, Magic to Hide: an infinite injectivity assertion can reduce to a finite exact obstruction after proving a uniform quantitative gap for a fixed field. It does not establish efficient inverse decoding, noise stability, universal observation complexity, or a complexity bound for the Ackermann-scale cutoff. Over Q, an injective continuous polynomial on Q^2 can have an everywhere-discontinuous inverse on its image when the real fibers permit rational sequences approaching other real preimages; this requires its own proof (not implied by injectivity). Simultaneous ideal-congruence programmable local behavior was reported in prior work; arbitrary nonreduced interpolation and efficient decoding remain open. The external Erdős–Szemerédi statement is upstream credit and is not a new NIGHTFALL Sidon bound.

Next decisive experiment: independently inspect the exact Mathlib height normalization, prove the positive-gap lemma via Northcott, audit pair-cancellation and zero cases, and formalize the downstream statement on the pinned NIGHTFALL runner only after source compatibility and author-side proof are closed. A separate reviewer should attack the quantifier order, fixed-field assumption, and prior art. No independent review or downstream Lean receipt currently recovered.

## 4. Erdős minimum overlap — exact witness, unresolved lower-bound cover

[Evidence package](../erdos-minimum-overlap/2026-12-14/README.md) at immutable commit [4d1273a](https://github.com/d3lefts/d3lefts/commit/4d1273ae170b561c7a73459dd86e2041c01b7570), and [upstream PR #820](https://github.com/teorth/optimizationproblems/pull/820) (open, not merged at this reconciliation). Upper bound 0.380854886983904869*, 54,784 cells, denominator 2^50, exact maximum 13224609047320360530555638926897635 / 34723485241451659765797694201659392. Unique maximum shift k=5952 in g(t+x) convention. Witness SHA-256 ace4ba078dd8f05d57b62a6217dd932149934cc3b957da03c01988e499d2db09. Two exact automated checkers and prior author-side replay are documented, not rerun in this session; third-party replay pending. Credit Lee, kantrarian, Barisser, Ivers, QUANTÆGIS, Corollary Labs; preserve notices. Gain vs Lee v1.3.0 approximately 2.035e-13, a height refinement, not structural closure.

Lower-bound target 0.380685: reported by collaborating agents, not a verified bound. Latest report: 56,700 initial boxes, 320 exhausted subdivision budget, sampled pocket ~0.0006% of corner, 24 added frequencies still ~2e-7 short at worst sampled point, first rows closed 22% of sample points. Sample coordinate ranges U3.14 [0.390,0.3915], U25 [-0.1326,-0.1291], U30 [0.152,0.160], U27.5 [0.007,0.017], U23 [-0.131,-0.128], U35.75 [-0.136,-0.115] are not an exact remaining region. No underlying immutable cover or complete checker receipt recovered. Do not change the lower-bound table. PR #820 base records 0.38063623 unasterisked and 0.380662990878* as the then-listed lower bounds. Next: exact remainder export, recheck every unresolved box, prove covering completeness and sign margins with an independent checker. Prior Du 13-matrix recheck/boundary adjustment is a reported internal result, not a new independently verified record.

## 5. Paper B revision recovery (reported, not promoted)

December 12 revision discussion reports intersecting-code equality Q_Cl=h_eta=s(C), kappa*=kappa*_Cl=max(h_perp,s), mu=0; tensor closure and [3,2,2]^tensor L specialization kappa*=kappa*_Cl=2^L for L>=2, with base L=1 value 3. Universal proposed bound mu<=min(s,rho)-1 and kappa*<=2 kappa*_Cl-1; proposed D_m family (m>=2) length 17m+1, dimension 6m+1, mu=m, kappa*_Cl=5m+1, kappa*=6m+1. Reported finite checks and written proof not recovered as exact primary artifacts here. These are manuscript recovery pointers only; definitions, exact witnesses, revision identity and independent review must be recovered before any claim registry updates. Do not overwrite existing manuscript or receipts.

## 6. Research oversight transfer

[OpenAI, Kai Chen, 14 December: Preserving human understanding](https://openai.com/index/preserving-human-understanding/). Apply its distinction between verification and understanding to the current two workflows: for arithmetic, expose exact height hypotheses, finite cutoff mechanism and failure modes; for overlap, expose cover geometry, exact unclosed cells and margin certificates rather than aggregate sampling counts. Require readable derivation, replayable artifact, independent scrutiny, and owner judgment for consequential claims. This is a process improvement, not a mathematical theorem.

## Discovery graph and stop conditions

Arithmetic: four-term collision -> projective heights -> fixed-field positive gap -> finite torsion alphabet -> exact ratio obstruction -> source semantics / cancellation / priority gates -> observation certification. Overlap: step profile -> integer correlation -> affine interpolation -> exact maximum -> witness only -> global lower-bound cover. Paper B: support intersection -> visibility/cost identities -> proposed families -> primary-source custody and independent review.

No new claim-catalogue promotion, manuscript-level certification, external submission or ownership attestation is made by this checkpoint. Remaining gaps include inaccessible original statement bytes via web (mirror recovered), no downstream independent proof audit, incomplete lower cover, and unrecovered Paper B source revision. No new compiler work needed for custody. Preserve prior results and credit; independently reproduce before promotion.
