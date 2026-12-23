# Distance saturation: when the edit threshold equals the quantum determination order

**23 December 2026.** Author-side extension under the umbrella `FLAGSHIP_UNIFICATION_20261223.md` (v2.0), §F. Drafted with Claude for the research owner, Devin J. Wright.

**Status.**
* The written proof below is ours. No outside expert has reviewed the proof or the priority. Lean work on Theorem DS is in PR 1384 (merged).
* *Priority (search dated 23 December 2026, not exhaustive).* For stabilizer phases, the order formula follows from Zhou (arXiv:0803.2747, Theorem 2) and Wu et al. (arXiv:1503.05421). The lower bounds and the tensor-code facts are standard or elementary. For arbitrary phases, the upper bound is a special case of our own earlier result, *Branch to Find, Magic to Hide* v2.2, Theorem 10.3 (`thm:sandwich`), because h_η = d under saturation. DS(b) is therefore an explicit evaluation of that theorem on this class of codes, not an independent result. A direct proof can instead use the known principle that a state fixed by its local supports is determined by its marginals (Chen et al., arXiv:1110.6583; Karuvade et al., arXiv:1902.09481). We did not find the arbitrary-phase bound in work by other authors in that search.
* Its inputs are published theorems of *Branch to Find, Magic to Hide* v2.2 (doi:10.5281/zenodo.25079019): Theorem `thm:clifford`, Theorem `thm:sandwich` and Lemma `lem:covering`. These are author-side proofs with finite checkers, not Lean.
* The exact checks in `check_dsat.py` (output in `check_dsat.out`) test hypotheses and predictions. They do not test the proof.

## Question

Umbrella §F3 observes that, for C_L = [3,2,2]^{⊗L}, the edit-certificate threshold of a point (P_* = d, §F1) equals the coherent determination order of *Geometry Before Coherence*. It states: "a theorem identifying the two orders for other codes is **not** claimed."

This note gives such a theorem for an explicit class of codes. The class is closed under tensor products, and it recovers the GBC statement, including its hypothesis L ≥ 2.

## Setting

* C ≤ F₂ⁿ is a binary linear code of dimension r ≥ 1, minimum distance d, and dual D = C^⊥.
* h_D is the least w such that dual words of weight ≤ w span D.
* A phase memory is ψ_ζ = 2^{−r/2} Σ_{c∈C} ζ(c)|c⟩ with |ζ| = 1.
* K(ψ) is the least k such that ψ is the only density matrix with its k-site marginals (UDA).
* K_s(C) = max_ζ K(ψ_ζ), the worst general phase order, and K_Cl(C) is the same maximum over Clifford (stabilizer) phases (Branch's notation).

**Definition.** C is *distance-saturated* if:
1. its minimum-weight codewords span C; and
2. every minimum-weight codeword meets every nonzero codeword. Equivalently, the support of each minimum-weight word is an information set: restriction to it is injective on C.

## Theorem DS

**(a) Universal lower bound.** For every code and every phase,

> K(ψ_ζ) ≥ d = P_*(point).

The edit threshold of umbrella §F1 is therefore always a lower bound for quantum determination.

**(b) Equality under saturation.** If C is distance-saturated, then

> K_Cl(C) = K_s(C) = max(h_D, d).

In particular, every phase memory, Clifford or not, is determined at that order.

**(c) Tensor closure.** If C₁ and C₂ are distance-saturated, then:
* C₁ ⊗ C₂ is distance-saturated;
* d(C₁ ⊗ C₂) = d₁d₂;
* h_D(C₁ ⊗ C₂) ≤ max(h_{D₁}, h_{D₂}).

Hence, for distance-saturated C₁, …, C_L with ∏dᵢ ≥ maxᵢ h_{Dᵢ},

> K_s(⊗ᵢ Cᵢ) = ∏ᵢ dᵢ = P_*(⊗ᵢ Cᵢ).

On this class the quantum determination order and the edit threshold coincide and are multiplicative, matching umbrella §F2.

## Proof

**(a)** Let k < d and |S| ≤ k. No nonzero codeword is supported in S. The S-marginal of ψ_ζ retains the entry |c⟩⟨c′| only if c + c′ is supported in S, so it retains only c = c′. Hence every k-marginal of ψ_ζ equals that of the dephased state ρ = 2^{−r} Σ_c |c⟩⟨c|. Since r ≥ 1, ρ ≠ ψ_ζψ_ζ*. ∎

**(b)** *Lower bound.*
* K_s ≥ K_Cl.
* K_Cl ≥ h_D: this is the dual lower bound in Branch `thm:clifford`, via the canonical phase.
* K_Cl ≥ d by (a), applied to a Clifford phase.

*Upper bound.* Branch `thm:sandwich` gives K_s ≤ max(h_D, h_η), where:
* h_η = min{k : C_k = C};
* C_k = span{g ≠ 0 : η(g) ≤ k};
* η(g) = wt(g) + cov(D|_{supp(g)^c}), by `lem:covering`.

For a minimum-weight word g, hypothesis 2 makes supp(g) an information set. So the coordinate forms on supp(g) span C*, the extra covering term is 0, and η(g) = d. By hypothesis 1 these g span C. Hence h_η ≤ d and K_s ≤ max(h_D, d). ∎

**(c)** View w ∈ C₁ ⊗ C₂ as an n₁ × n₂ matrix whose columns lie in C₁ and rows in C₂.

* *Minimum-weight words are products.* A nonzero w has a nonzero column, so it has at least d₁ nonzero rows. Each of those rows has weight at least d₂, so wt(w) ≥ d₁d₂.

  Suppose equality holds. Then w has exactly d₁ nonzero rows, each of weight exactly d₂. By the symmetric argument it has exactly d₂ nonzero columns, each of weight exactly d₁. All its ones therefore lie in a d₁ × d₂ rectangle R × S, which they fill. Hence w = 1_R ⊗ 1_S, with 1_R and 1_S minimum-weight words of C₁ and C₂. Conversely, every such product has weight d₁d₂. (This is classical for d(C₁ ⊗ C₂) = d₁d₂; see MacWilliams–Sloane, Ch. 18.)
* *Hypothesis 1.* Products of spanning sets span the tensor product.
* *Hypothesis 2.* Restriction of C₁ ⊗ C₂ to R × S equals π_R ⊗ π_S. Both maps are injective by hypothesis 2 for the factors, and a tensor product of injective linear maps is injective.
* *Dual generation.* (C₁ ⊗ C₂)^⊥ = D₁ ⊗ F^{n₂} + F^{n₁} ⊗ D₂ is spanned by the words u ⊗ e_j and e_i ⊗ v, where u and v range over generators of D₁ and D₂. These have weights wt(u) and wt(v).

The final equality follows from (b), with max(h_D, ∏dᵢ) = ∏dᵢ. ∎

## Consequences

| Code | Prediction max(h_D, d) | Independent value | Agreement |
|---|---|---|---|
| Repetition [n,1,n] | n | Branch Table `tab:codes`: n | ✓ |
| Even weight [3,2,2] | max(3, 2) = 3 | Branch: 3 | ✓ |
| Simplex [7,3,4] | max(3, 4) = 4 | Branch: 4 | ✓ |
| [3,2,2]^{⊗2} | max(3, 4) = 4 | Branch: 4 | ✓ |
| [3,2,2]^{⊗L}, L ≥ 2 | 2^L | GBC v4.1 (coherent order 2^L, stated for L ≥ 2) | ✓, and the L ≥ 2 boundary is explained: at L = 1, h_D = 3 > d = 2 |
| Simplex [2^m−1, m, 2^{m−1}], m ≥ 3 | 2^{m−1} | not independently checked for all phases | — |
| Simplex ⊗ [3,2,2]; Rep₃ ⊗ Simplex | 8; 12 | not independently checked for all phases | — |
| Hamming [7,4,3] | hypothesis 2 fails; max(h_D, d) = max(4, 3) = 4 | Branch: 4 | equal, although DS does not apply |
| RM(1,m), m ≥ 3 | hypothesis 2 fails (a hyperplane's complement carries a codeword) | Branch: 2^{m−1} + 1 = d + 1 | strict gap |
| Branch's [22,7,5] code | hypothesis 2 fails (dimension 7 > d = 5) | Branch: K_Cl = 9, K_s = 10 | strict gap |

**Simplex codes are distance-saturated.** All nonzero words have weight 2^{m−1}, and any two meet because 2·2^{m−1} > 2^m − 1. The dual Hamming code is generated by weight-3 words.

**Hypothesis 2 is sufficient but not necessary.** Among the tested codes where it fails, the order strictly exceeds max(h_D, d) for RM(1,m) and the [22,7,5] code, but equals it for Hamming [7,4,3].

*Hamming [7,4,3], directly.* Every nonzero dual word has weight 4, so h_D = 4 and the uniform phase needs order 4. For the upper bound, take a weight-3 word g and add one point to its support to get a 4-site window S. The complement of S has three sites and is not the support of a codeword, so restriction to S is injective on C. The marginal on S then fixes the phase ratio between c and c + g for every c. The weight-3 words span C, so every phase is determined at order 4. The exact check is `check_hamming.py`.

## Relation to the umbrella

* **§F1–F3.** DS(a) turns the observed coincidence into an inequality valid for every code: edit threshold ≤ quantum determination order. DS(b) and DS(c) give an equality class closed under tensor products, so §F3 holds beyond C_L.
* **§G.** It is not affected. DS concerns points only, consistent with the failed tensor law for parameter subspaces.
* **§F4 (concatenation).** It remains open. DS treats tensor products, not concatenated codes.

## Prior art and remaining gates

* DS(a) is a standard distance argument: classical distance hides coherence, as in Knill–Laflamme-type reasoning. No priority is claimed for it.
* The stabilizer criterion and Branch's Sandwich are inputs, credited above.
* What is proposed here:
  * the distance-saturation criterion;
  * the exact formula max(h_D, d) on that class;
  * tensor closure;
  * the comparison of that order with the edit-certificate threshold. That the threshold of a point equals d is known (Tohăneanu 2010; credited in umbrella §F1).

  A priority read was made on 23 December 2026; its result is in the Status section above. Of Branch's own references it covered WYWWQG15, and WL08 through its abstract and main statement only. LPW02, LW02 and JL05, complete forward citations, and some older coding-theory sources were not checked.
* **Next:**
  1. Lean for DS(a) and DS(c). Both are finite linear algebra; (c) needs only the product-code weight argument.
  2. Re-verify the simplex and product rows with Branch's checker (simplex [15,4,8]; the two products above).
  3. Test whether hypothesis 2 can be weakened to "minimum-weight supports cover all dual characters". The Hamming code already satisfies the formula, by the direct argument above.

## Lean status (23 December 2026)

Receipt run **51405226332** (after the rename; first passed in 51404400800) (`nightfall-certify`, pinned Lean 4.36.0-rc2 and Mathlib 9d581dff; unit `.nightfall/units/ds-product-code.json`). All five modules compiled and were replayed in the kernel without cache. The named axiom audit shows only propext, Classical.choice and Quot.sound for each of the 28 declarations. Index types are arbitrary finite types with decidable equality, and the field is arbitrary with decidable equality.

* **`DSProductCode`**: `weight2_ge`, `tensor_infoSet` and `minWeight_rankOne`, with helpers. These cover the product-distance part, the minimum-words-are-products part and the information-set part of DS(c).
* **`DSPointThreshold`** and **`DSPointThresholdDistance`**: umbrella §F1 in full, as `point_threshold`. If every nonzero point has at least d nonvanishing coordinate forms, then the ideal of r-fold products of distinct forms equals 𝔪^r for every r ≤ d. If some nonzero point has exactly d, equality fails for every r > d.
* **`DSTensorThreshold`**: umbrella §F2 for points, as `tensor_point_threshold`. The tensor code has generator `tensorGen L₁ L₂ (i₁,i₂) (j₁,j₂) = L₁ i₁ j₁ · L₂ i₂ j₂`. If the factors have minimum distance exactly d₁ and d₂, its point threshold is exactly d₁·d₂, with saturation for r ≤ d₁d₂ and failure for r > d₁d₂. The ingredients are:
  * `row_codeword` and `col_codeword`: the rows and columns of a tensor codeword are codewords of the factors;
  * `tensor_distance`: distance at least d₁d₂, via `weight2_ge` and injectivity of the factor codes;
  * `weightAt_prodPoint`: weights multiply on product points, so the bound is attained.

**Scope.** `point_threshold` concerns the r-fold product ideals of the coordinate forms, over any field. It says nothing about the edit ideals J_r. `LEAN_COVERAGE.md` notes that the identification with J_r holds only over infinite fields and fails over F₂.

**Covered by the Flagship Lean thread** (`LEAN_COVERAGE.md`, merged in PR #1384): DS(a), DS(b) (by a direct proof), DS(c) including the dual order, the L-factor versions, and the GBC pure-state order 2^L for L ≥ 2. The product-code lemmas above overlap with that thread's `tensorDistance` and `tensorMinWords`. They are kept because the §F2 module is built on them. The column map was renamed `matCol` to avoid a clash with that thread's `col` in the shared namespace.

**Not in Lean:** §F2 beyond points (umbrella §G claims no tensor law there), and the items listed under "Not covered" in `LEAN_COVERAGE.md`.
