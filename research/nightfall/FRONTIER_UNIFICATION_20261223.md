# Frontier unification of NIGHTFALL's strongest findings

> **Superseded in part (23 Dec 2026).** The owner's umbrella `FLAGSHIP_UNIFICATION_20261223.md` (v2.0) is authoritative.
> * **F2:** its algebraic half is already a Lean theorem. Arc orders of composites combine min-plus (`minplus_law`, *Calculus of Structure* Thm 4.12). Only the bridge from that law to *Branch*'s glued orders remains open.
> * **F1:** the point-threshold part is umbrella §F1–F2.
> * **The §F3 identification beyond C_L** is addressed in `distance-saturation-20261223/THEOREM.md`.


**23 December 2026.** Drafted by Claude for the research owner.

**Status:** research proposals only. Nothing below is proved here. Each frontier names the results it unifies (with their own status), a precise conjectural statement, and a first decisive test that uses data already in the repository.

**Inputs:**
* the 17 Zenodo records of the NIGHTFALL community, as of 23 Dec 2026;
* `FLAGSHIP_UNIFICATION_20261202.md`;
* `2026-12-22-reconciliation/FINDINGS.md`;
* `structural-transition-theory-20261222/`;
* `recoverability-symbolic-edit-20261222/`;
* the *Branch to Find, Magic to Hide* source;
* `observation-unification/MEASURE.md`.

**Not restated here.** The following already exist and are inputs, not proposals:
* the shared representation (quotient, direct observable span, generated algebra, resource filtration);
* the exact linear-code identities: invisible character-phase bits = complement common information = sequential seed = r − A_k; the R_k observable-rank hierarchy; the tensor-rank filtration of [3,2,2]^{⊗L} (all `FLAGSHIP_UNIFICATION_20261202.md`);
* the certificate–information duality CI (`MEASURE.md`).

---

## F1. Composition signatures: a localization dichotomy under tensor composition

**Unifies.** On the tensor code C_L = [3,2,2]^{⊗L} and its relatives, the repository has computed many resources exactly. They split into two growth classes as L increases:

| Resource | Value as a function of L | Source (status) |
|---|---|---|
| Dual distance; geometry from marginals | 3 (constant) | GBC v4.1 (published) |
| Primitive fiber multiplicity at degree d | Θ(L^{d−1}) | Nullity v4.0 (Lean E2E); #1296 |
| Fixed-T classical simulation | O(L^{2T−1}) | Nullity v4.0 (Lean E2E); connected cluster #1257 (paper) |
| Coherent-state determination order | 2^L (code distance) | GBC v4.1 |
| Mixed-state determination order | 2·3^{L−1} (maximum weight) | GBC v4.1; `FLAGSHIP_UNIFICATION` §D |
| Static query-local representation | exponential in L | Paper VI (Lean #1212); robust #1228 |
| Seven-share transport | read risk R_L(q) = R_0(⌊q/3^L⌋); marginal distance d_k = d_{⌊k/3^L⌋}; magic price 10·3^L vs 9·3^L | Branch Thm K (published v2.2; finite checker) |

**Conjecture F1 (localization dichotomy).** For iterated tensor or concatenated encodings, every observation resource falls into one of two classes:
* **Polynomial in L:** resources that are determined by circuits of bounded size in the code's matroid. Examples: marginal geometry, primitive fibers, fixed-degree estimation cost.
* **Multiplicative in L:** resources that require separating codewords of extremal weight. Examples: coherent and mixed determination, static representation, transport caps, the magic price.

Equivalently, a resource is polynomial in L exactly when it factors through the bounded-circuit structure.

**Mechanism.**
* *Polynomial class:* Lovitz–Petrov circuit localization. A size-s circuit varies in at most s − 2 tensor factors, which is the input to Nullity and #1229.
* *Multiplicative class:* product distance d(C⊗D) = d(C)·d(D), and the exact floor-scaling of Theorem K.

**Why it is new.** Each row above is a separate theorem. No document states the classification or explains, by one principle, why GBC's separation and the Paper VI vs Nullity separation have the same cause.

**First test.**
1. Write a precise definition of "factors through bounded circuits".
2. Check it against every row of the table.
3. Probe the boundary with the non-primitive support count 3^{L−1} − 1 (FIVE_FRONTIERS §B). It grows exponentially yet is built from bounded circuits. Since it is a *count*, not a cost, it shows the classification must be stated for costs that respect quantum cancellation.

**Risk.** Resources mixing both kinds, such as determination of non-stabilizer phases, may sit strictly between the classes.

---

## F2. Min-plus composition of visibility orders (*Calculus of Structure* ⟹ *Branch*)

**Unifies.**
* ***The Calculus of Structure*** (published 23 Dec; 300 Lean declarations, standard axioms only). For block encodings, over any field and arbitrary subsets, J_r(A × B) = Σ_{i+j=r} J_i(A)·J_j(B), above and below the code distance.
* **Structural Transition Theory** (22 Dec; paper): at fixed radius the edit ideal saturates to the symbolic power I^(r), with an effective cutoff.
* **Recoverability flagship Thm 7.1 via Thm 6.1** (manuscript): for flat rational phase encoders, simultaneous visibility orders equal edit-ideal arc orders.
* ***Branch***: gluing m copies of the [22,7,5] code along one shared bit gives worst stabilizer and general orders 9m and 10m.
* **Local Recovery** (manuscript): three-block profile conditions y ≤ u ≤ v ≤ 1.

**Conjecture F2.** Taking arc orders e_r(·) = ord_γ J_r(·) on product arcs, the composition law yields an infimal convolution:

> e_r(A × B) = min_{i+j=r} ( e_i(A) + e_j(B) ).

* The inequality ≥ follows from ord(Σ) ≥ min ord and ord(J_i J_j) = ord J_i + ord J_j. Equality needs a non-cancellation argument along generic product arcs.
* Combined with Thm 7.1, **quantum visibility profiles would compose by min-plus convolution under block composition.**
* Branch's linear growth (9m, 10m) and the magic gap m would then be corollaries.

**Why it is new.** It would derive computationally observed quantum phenomena from a Lean-formalized algebraic composition law. No repository document connects *Calculus of Structure* to *Branch* or Local Recovery.

**First test (cheapest decisive experiment in this note).**
1. Compute single-block visibility profiles from the existing Branch checker (`verify_all.py`, the [22,7,5] suites).
2. Form their m-fold min-plus convolution.
3. Compare with the published 9m and 10m.

The shared gluing bit means Branch's construction is not a pure block product. Agreement would show the law survives one shared coordinate; disagreement would locate the correction term exactly.

**Risk.** Thm 7.1 covers rational phase encoders, while Branch's phases are hypergraph-state phases on binary codes. The transfer hypotheses must be checked first.

---

## F3. Transcript common parts as the missing lower mechanism for CI

**Unifies.**
* CI's open lower side (`MEASURE.md`): its lemmas are ad hoc, and the Forrelation calibration imports an unchecked estimate.
* The exact linear-code identities (`FLAGSHIP_UNIFICATION` §B): invisible character-phase bits = complement common information = r − A_k, and parallel Wyner minus common part = A_k − P_k.
* *Generation and Extraction* v6.1 (manuscript): a Wyner/Gács–Körner decomposition at adaptive transcripts.
* *Global Self-Projection* (published): M_hom = M_central + C_W(X|Y) + Γ for linear networks.

**Conjecture F3 (sandwich by common parts).** For every finite source, classical observation cost of degree-d targets lies, up to polynomial factors, between a transcript-conditional Gács–Körner (extractable common part) charge and a transcript-conditional Wyner (generation) charge. The gap is governed by the (A_k − P_k)-type term.

* For linear codes the generation/extraction side is already exact (§B).
* The new step is a lemma: estimating any target correlated with the transcript Gács–Körner part forces the transcript to extract it. Lemma I″ (mean gap), applied to the common-part variable, is the natural route.

**Why it matters.** It replaces CI's assembled lower lemmas by one information-theoretic invariant that the repository already computes exactly on linear codes. That turns CI from a two-toolkit completeness conjecture into a common-information sandwich.

**First test.** For the linear families with known cost:
* Bernstein–Vazirani: Θ(k);
* tensor rows: poly(L);
* duplicated bits;
* parity.

Compute the transcript Gács–Körner charge under the optimal known policies and check whether it matches the cost order. Duplicated bits are the critical case: large C_W, easy cost.

**Risk.** Gács–Körner is often zero for correlated sources even when estimation is hard (Forrelation). The charge may need its approximate variant (e.g. via maximal correlation), which reintroduces analytic difficulty.

---

## F4. One recovery price across topology and arithmetic (exploratory)

**Unifies.**
* ***Branch*** (published v2.2): continuous adaptivity collapses to a fixed questionnaire whose price is the least Euclidean embedding dimension of X. One branch gives dim X or dim X + 1, with a Čech ℤ₂ obstruction, sharp on van Kampen–Flores complexes.
* **Paper III:** real phase retrieval needs 2n − 1 readings under continuity and n + 1 for unrestricted adaptivity, with special dimensions n = 2^k + 1, 2^k + 2.
* **Paper IV:** finite-field rank–phase decomposition, with unbounded adaptive vs nonadaptive separations via intersecting codes.
* **EFSC** (published 20 Dec; Lean companion): uniform high-power torsion-coset catalogues and an injectivity dichotomy for powered polynomial maps over number fields.

**Proposal.**
1. **Check first** whether *Branch* states that Paper III's thresholds are its X = phase-orbit-space case. The special dimensions match classical embedding results for projective spaces. If *Branch* already says so, record it as existing.
2. **Frontier:** an arithmetic analogue for recovery from power measurements over finite fields and number fields. The ambiguity is the torsion-coset or phase group. The fixed price would be an injective-dimension invariant of the quotient. The adaptive price would be capacity plus an obstruction term, playing the role of the Čech class.

**Status.** Exploratory. No precise conjecture yet.

---

## Priority

| Rank | Frontier | Why |
|---|---|---|
| 1 | **F2** | Precise, falsifiable with an existing checker in hours, and it connects a Lean-certified monograph to published quantum results |
| 2 | **F1** | Broadest explanatory payoff. The classification can be stated now and checked against seven computed rows. |
| 3 | **F3** | Strategic for CI. Its first test is cheap on linear families. |
| 4 | **F4** | Exploratory; begins with a priority check |

Failed and corrected conjectures from earlier work remain on record:
* raw fiber multiplicity → intrinsic fibers;
* the frame form of Conjecture E;
* the four-cost comparison, which already exists in GBC.
