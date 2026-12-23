# Coverage of the frozen manuscript (22 December 2026) by the Lean package

> **Revised 23 December 2026.** Rows were corrected after a check of each
> entry against this package's own Lean source (the files inside
> `NIGHTFALL_recoverability_lean_frozen_20261222.zip`, unchanged). The previous
> table is kept as `COVERAGE_20261222.md`; the copy inside the ZIP is that
> previous version. See "Corrections of 23 December" at the end. A second pass
> the same day added new Lean, shipped as
> `NIGHTFALL_recoverability_lean_20261223.zip`; see "Additions of 23 December".
>
> **Which PDF.** The README hash `217400182df4…` is a 44-page build of
> 22 December 2026, 21:14 UTC (`A_Structural_Theory_of_Recoverability_2.pdf`).
> Its numbered results are the same, in the same order, as the 43-page
> v_final build (SHA-256 `dc4a56bf…`, 21:02 UTC); the 44-page build only adds the
> prose listed below. So the numbers in this table are also the 43-page
> v_final numbers, and no number map is needed. They are not the numbers of the
> 52-page edition (`ca5caa36…`).

"A Structural Theory of Recoverability", frozen PDF of 22 December 2026. Its
mathematics matches the final source archive: the PDF adds only the paragraph
in 1.1, Section 1.3 (Relation to prior work), the remark before Proposition 3.1,
the "Formal verification scope" paragraph and references 29–42.

Status key:

- **New**: formalized in this package. Built from a clean Lean 4.36.0 /
  Mathlib `fc4f59e5` build. `#print axioms` lists only `propext`,
  `Classical.choice` and `Quot.sound`. No `sorry`.
- **Bundled**: author-side Lean that ships with the final source
  (`replay/Recoverability_v6_Source.zip`, `lean/`). It was rebuilt here and its
  283 audited names pass the same axiom check. Its scope is the one in the
  bundled `VERIFICATION_LEDGER.md`. Its statements were not re-audited line by
  line against the frozen text, except where this table notes it.
- **Partial**: only the named ingredients are in Lean; the rest is a written argument.
- **Not formalized**: no Lean statement. The reason is given.

The matching of bundled declarations to frozen result numbers comes from the
declaration names and docstrings and the bundled ledger, which uses older
numbering. The rows marked **New** were checked statement by statement against
the frozen text.

Declaration names are in namespace `Nightfall.Recoverability`.

## Modelling conventions for the new results

- Base field: any field `K` (in the paper, `ℝ` or a number field `k`).
  Theorems 2.7 and 2.8 also assume `CharZero K`. Corollary 2.6 assumes `K` is
  infinite. Both hold for `ℝ`.
- `I(D)` is `vanishingIdeal D`: polynomials vanishing on the set `D ⊆ K^n`.
  The hypothesis `I(A) = (g)` is stated as `vanishingIdeal A = Ideal.span {g}`,
  as in the paper.
- `Z_r = E_{r-1}(Φ(A))` is `cappedNeighborhood t A (r - 1)`, the union of
  edit cylinders with at most `r - 1` edited coordinates.
  `J_r = Φ^* I(Z_r)` is `restrictedIdeal`.
- An analytic arc `γ` is represented by its pullback ring homomorphism
  `ψ : K[a] → K⟦ε⟧` (for a real analytic arc, `f ↦` the Taylor series of
  `f ∘ γ`). `ord_0(f ∘ γ)` is the order of that power series. Lean does not
  prove that this order agrees with the analytic vanishing order of a real
  analytic germ. That is the standard identity of a germ with its Taylor series.
- `α = idealOrder ψ I(A)` and `e_r = liftedOrder ψ t A r`, which by
  `liftedOrder_eq` equals the order of `J_r`.

## Section 2

| Result | Status | Lean declarations | Remaining obligation / reason |
|---|---|---|---|
| (2.1)–(2.3), definitions | Bundled | `EditCylinder`, `EditNeighborhood`, `cappedNeighborhood`, `AgreeOutside` | — |
| Prop 2.1 (realizability criterion) | Partial (bundled) | `noCross_iff_entries`, `hyperbola_no_continuous_zero_set` | The converse is Theorem 6.1, which is not formalized. Passing from zero visibility to rational functions without poles is written. |
| Ex 2.2 (hyperbola) | Bundled | `hyperbola_edit_iff`, `hyperbola_arithmetic_bad`, `hyperbola_edit_not_closed`, `hyperbola_no_continuous_zero_set` | The remarks on Zariski closure and on the projection of `y² = x` are not formalized. |
| Lemma 2.3 (erasure principle) | **New** + bundled | `erasure_iff`, `erasure_of_lt_weight` (new); `linear_singleton`, `linear_singleton_at_most`, `retained_dimension`, `code_distance`, `retained_exists` (bundled) | — |
| Thm 2.4 (algebraic edit lift) | Bundled | `cappedNeighborhood_polynomial`, `cylinder_polynomial_iff`, `real_union_certificate`, `cappedNeighborhood_trace`, `exact_field_trace`, `codeword_neighborhood_iff`, `cappedNeighborhood_disjoint`, `separated_cylinders`, `cappedNeighborhood_nontrivial`, `linear_singleton_at_most` | Effectiveness is the explicit construction. No complexity claim is made. |
| Rem 2.5 | Bundled | `codeword_neighborhood_iff`, `code_distance` | — |
| (2.6) vanishing ideals | Partial (**new** + bundled) | `cylinder_vanishingIdeal` (new: radius `m−1`, no residuals), `vanishingIdeal_union` (bundled) | The general formula at radius `< m − 1` with residual equations, and the real-radical computation, are not formalized. |
| Cor 2.6 (orders on encoded arcs) | **New** | `restricted_le_vanishing`, `pow_le_restricted` (`I(A)^(P choose r−1) ⊆ J_r ⊆ I(A)`), `arc_order_sandwich` (`α ≤ e_r ≤ (P choose r−1) α`), `arc_order_one` (`e_1 = α`) | The arc convention above. "Theorem 7.1 realizes these orders" is the physical statement, not formalized. |
| Thm 2.7 (deepest-deficit order) | **New** | `cylinder_vanishingIdeal`, `interp_prime`, `deepest_vanishingIdeal` (`I(Z_m)` generated by the product of class representatives), `deepest_order` (`e_m = N_g α`), `interp_not_associated`, `deepest_order_generic` (`N_g = (P choose m−1)` without translation invariance) | — (the non-association step evaluates along a translation instead of the paper's derivative argument; the hypothesis is the same) |
| Thm 2.8 (intermediate deficit) | **New** | `restricted_le_pow_span` (`J_r ⊆ (g)^r`), `hypersurface_order_bounds` (`rα ≤ e_r ≤ (P choose r−1)α`), `restricted_eq_pow_span_of_disjoint`, `exists_disjoint_nodes`, `hypersurface_order_eq` (`P ≥ rp ⇒ J_r = (g)^r`, `e_r = rα`) | — |
| Ex 2.9 (parabola) | **New** (parabola part) | `parabola_certificate_mem`, `parabola_certificate_restrict`, `parabola_vanishingIdeal`, `parabola_irreducible`, `parabola_noTranslation`, `parabola_orders`, `parabola_deepest_order`: `(e_1, e_2, e_3) = (α, 2α, 6α)` | The hyperbola (`e_2 = 3α`) and the node counts for `g = a_1` are not formalized. They are short finite checks. |
| Rem 2.10 | Not formalized | — | A remark (reducible squarefree `g`). The paper states the intermediate case is open. |
| (2.7) `H_s`, certificates | Partial (bundled) | `real_union_certificate`, `polynomial_union_certificate` | The degree bound is not formalized. |
| Prop 2.11 (equality trees) | Partial (bundled) | `thresholdScan_charge`, `thresholdScan_correct`, `no_finite_affine_tree_parabola`, `parabola_finite_tests`, `Affine2.restrictParabola` | The binary-search count `⌈log₂(m+1)⌉` is not formalized. |
| Rem 2.12 | — | — | Remark on computation. |

## Section 3

| Result | Status | Lean declarations | Remaining obligation / reason |
|---|---|---|---|
| Prop 3.1 (optimal decoding) | Partial (bundled) | `physical_decoder`, `dilation_optimum`, `worst_input_optimum`, `regional_decoder`, `decoder_threshold`, `full_singular_bases` | Proved for finite amplitude arrays with Stinespring isometries. The channel representation theorem and the identification with a physical partial trace are written arguments. |
| (3.2) loss identity | Bundled | `bell_loss_identity`, `bell_loss_at_site` | Same model caveat. |
| Cor 3.2 | Partial (bundled) | `regional_decoder`, `erased_label_ceiling` | Same. |
| Thm 3.3 (disc or point) | Partial (bundled) | `coherenceDisc_fiber`, `gram_two_half_coherence`, `unit_gram_disc_realization` | The reduction from arbitrary competing density matrices is written. |
| Prop 3.4 | Not formalized | — | Not in the bundled package. |

## Section 4

| Result | Status | Lean declarations | Remaining obligation / reason |
|---|---|---|---|
| Lemma 4.1 (equal mixtures) | **New (23 Dec)** | `mass_mixture`, `equal_mixture` | — (any finite set of points; `mass_mixture` is the unnormalised form on total mass `N`, by induction on `N`) |
| Lemma 4.2, Prop 4.3, Thm 4.4, Ex 4.5, Cor 4.6, Prop 4.7 | Not formalized (only supporting scalar lemmas are bundled) | `PhaseTable`, `Phase` scalar lemmas | The ledger lists "supporting scalar phase, matrix and profile lemmas" only. The profile constructions on binary supports are written. Ex 4.5 is checked numerically by the bundled `checks/profiles.py`, which is not Lean. |

## Section 5

| Result | Status | Lean declarations | Remaining obligation / reason |
|---|---|---|---|
| Thm 5.1 (product phases) | Partial (bundled) | `sorted_product_profile_iff` | Numerical profile condition only. The tensor trace-norm factorization is written. |
| Thm 5.2 (constant visibility) | Not formalized | — | The listed product-profile lemmas do not touch Theorem 5.2 (corrected 23 Dec). |
| Cor 5.3 | Partial (bundled) | `product_profile_envelope`, `product_profile_pair_realization`, `product_profile_pair_iff` | Product-phase line only, as a numerical statement: the sorted product profile region is exactly `y^(m−t) ≤ x^(m−s)`, every pair in it is realized by a sorted product profile. The unrestricted line (which uses Thm 5.2) and the physical realization are written. |
| Lemma 5.4 (half-sign bound) | Not formalized | — | `localNorm_bounds` only shows `0 ≤ √(H²/(H²+G²)) ≤ 1`. It is not the half-sign bound or any part of it (corrected 23 Dec). |
| Prop 5.5 | Not formalized | — | The ledger lists the physical mixed conditional norm bound as remaining. |
| Lemma 5.6 | Bundled | `asymmetric_table_existence` | — |
| Thm 5.7 | Partial (bundled) | `asymmetric_table_existence` (Lemma 5.6) | Only the table of Lemma 5.6 is in Lean. Necessity (monotonicity), the block allocation on `D_m`, `E_m` and the profile (5.7) are written. `above_split_table_existence` is Lemma 5.11, not an ingredient of 5.7 (corrected 23 Dec). |
| Cor 5.8 | Partial (bundled) | `fidelity_gap_maximum`, `fidelity_gap_limit` | Numerical extremum only. Physical attainability is written. |
| Lemma 5.11 | Bundled | `above_split_table_existence` | — (same hypotheses `0 ≤ u ≤ v ≤ 1`, `uv ≤ y ≤ u` and the same three means; moved out of the partial group 23 Dec) |
| Cor 5.9, 5.10, Thm 5.12, Cor 5.13 | Partial (bundled) | `split_three_profile_iff`, `product_three_profile_iff`, `numeric_three_region`, `strict_coupled_half_profile`, `mixed_sign_table_properties` | Numerical regions only. The physical support geometry is written. |

## Section 6

| Result | Status | Lean declarations | Remaining obligation / reason |
|---|---|---|---|
| Thm 6.1 (simultaneous local optimum) | Not formalized; scalar ingredients bundled | `scalar_two_chain_realization`, `polynomialEndpoint`, `productVisibility`, `phaseTable_unit`, `safety_bounds` | This is the principal theorem. It needs the physical phase families on binary supports, analytic arc orders through the ideal-generator argument, and Lemma 6.7. None of these is in Lean. |
| Ex 6.2, Lemmas 6.3–6.7, Thm 6.8 | Not formalized (scalar pieces bundled for 6.3, 6.6) | `productVisibility_zero`, `productVisibility_one`, `perturbation_bound` | As above. |

## Section 7

| Result | Status | Lean declarations | Remaining obligation / reason |
|---|---|---|---|
| Thm 7.1 (edit-chain transfer) | Partial (bundled) | `two_chain_geometry`, `scalar_two_chain_realization` | Both chains are polynomial and separated in Lean. The physical encoder realizing them is not formalized (it needs Thm 6.1). |
| Ex 7.2 | Partial (bundled) | hyperbola lemmas, `two_chain_geometry` | Same. |
| Cor 7.3 | Partial (**new**) | Lifted-ideal side: Thm 2.7, Thm 2.8 declarations above | Physical attainment of those orders goes through Thm 7.1 and is not formalized. |

## Section 8

| Result | Status | Lean declarations | Remaining obligation / reason |
|---|---|---|---|
| Thm 8.1, Cor 8.2 | Not formalized | — | `powerOrder_transfer` and `zeroGerm_transfer` are general facts about functions comparable near zero. They prove no part of either statement (corrected 23 Dec). |
| Thm 8.3 (width and adaptive obstruction) | Bundled (full) | `affine_arrangement_width_iff`, `affine_clause_rank_lower`, `affine_clause_rank_upper`, `Support.affine_cd`, `Support.polynomial_cd`, `affine_adaptive_bound`, `polynomial_adaptive_bound` | Both inequalities and the closed-field polynomial version. `cd` is defined from an explicit injective resolution of the polynomial ring (`Support.RingResolution`, `Support.cd`), so Lean needs no Čech comparison; the paper's Čech description is cited. The modules `Support`, `LocalBound`, `RingResolution`, `WidthBound`, `Adaptive`, `Descent` are in this package's bundled Lean but not on d3lefts commit `a08bdc7e`, which has only the static width part. |
| Lemma 8.4, Thm 8.5, Thm 8.6, Cor 8.7 | Not formalized | — | The cohomology computations for the incidence families are written. |
| Prop 8.8 | **New (23 Dec)** | `exact_minimizer_charge` (with `EqualityTree.vanishing`, `run_eq_of_path`, `singleRow`) | — (model: `M ≥ 2` rows in `K^m` over an infinite field, affine tests, the existing `EqualityTree` charge counting vanishing answers, output an index of a minimum-support row) |

## Section 9 (conditional on (PS))

| Result | Status | Lean declarations | Remaining obligation / reason |
|---|---|---|---|
| Hyp 9.1, 9.2 | Hypotheses | — | Kept as hypotheses. The bundled arithmetic interface states the external power-sum input explicitly. Nothing here discharges it. |
| Thm 9.3, Cor 9.9; Thm 9.4 and Thm 9.8 except the clauses below | Partial (bundled; external chain not rebuilt here) | `ArithmeticExtraction.lean` (needs `lsernau/abc-lean@6b1a33c`), `verifiedCatalogue_correct`, `kernel_certificate_sound`, `kernel_certificate_complete`, `real_label_rational_witness` | The core catalogue and certificate lemmas were rebuilt. The 45-module arithmetic extraction was **not** rebuilt in this session. It needs the external `abc-lean` closure; see `audit_arithmetic.sh`. |
| Thm 9.4, last clause (a collision at every positive exponent when `C ⊄ Δ`) | **New (23 Dec)**, unconditional | `coset_collision_all_exponents`, `exists_uniform_offdiag`, `TorsionCoset` | — (any function `F`, any field of characteristic zero; the witness is explicit in the proof, and no program is extracted) |
| Thm 9.4, first equivalence | **New (23 Dec)**, from the named hypothesis `HighPowerRigidity` | `injectivity_dichotomy`, `not_injective_of_coset` | `HighPowerRigidity F w` is the (PS) part of Theorem 9.4: if every torsion coset of `{F X = F Y}` is diagonal, then above some `N`, `F ∘ [n]` is injective exactly for `n` coprime to `w`. The direction "some exponent injective ⇒ all cosets diagonal" needs no hypothesis. |
| Thm 9.8, last two clauses | **New (23 Dec)**; parity from `HighPowerRigidity F_z 2` | `template_collision`, `block_grouping`, `real_parity`, `real_root_of_unity` | The parity clause takes `w = 2` in the hypothesis; `real_root_of_unity` shows the only real roots of unity are `±1`. The computability of `N(z)` is not formalized. |
| Lemma 9.5 | **Lean (rebuilt 23 Dec)** | `binomial_split_coset_classification`, `presentedBinomialCatalogue_exact` (folder `efsc_b74ed293/`, from d3lefts commit `b74ed293`); bundled `laurent_sign_and_kernel`, `rational_laurent_witness` for the real `±1` case | Rebuilt here against the same pins with standard axioms only. The first gives the finite union of torsion cosets (Smith form, torsion phases); the second gives an executable catalogue from the field presentation, exact on unit points. "Retained cosets lie in the algebraic zero locus" is proved for the `k`-points of each piece, not separately over the algebraic closure. |
| Cor 9.6 (univariate test) | **New (23 Dec)**, from `HighPowerRigidity` | `univariate_test`, `univ_cosets_diagonal`, `laurent_exponent_eq` | "Otherwise no positive exponent works" is unconditional. The equivalence and "all sufficiently large coprime exponents work" use the named hypothesis for this map. |
| Prop 9.7 (unconditional) | Bundled | `gridObs_torus`, `gridObs_injOn`, `uniObs_not_injective` | — |

## Section 10

| Result | Status | Lean declarations | Remaining obligation / reason |
|---|---|---|---|
| Prop 10.1, Cor 10.2 | Partial (bundled) | `polynomialEndpoint`, `scaled_group_zero` | Analytic monodromy is written. |

## Additions of 23 December (second pass)

New Lean modules: `Nightfall/EqualMixture.lean` (Lemma 4.1),
`Nightfall/ExactMinimizer.lean` (Prop 8.8), `Nightfall/CosetCollision.lean`
(Theorem 9.4, last clause), `Nightfall/Univariate.lean` (Theorem 9.4's first
equivalence from `HighPowerRigidity`, Corollary 9.6, Theorem 9.8's last two
clauses), and `efsc_b74ed293/` (the two EFSC theorems for Lemma 9.5, rebuilt
by `audit_efsc.sh`). `audit_ci.sh` now audits 337 names (321 earlier, 16 new),
all with only `propext`, `Classical.choice` and `Quot.sound`, and rejects five
new negative controls (`NegativeDec1`–`NegativeDec5`).

The only hypothesis added is `HighPowerRigidity`, the (PS) part of
Theorem 9.4, stated as a definition and passed as an explicit argument.

## Corrections of 23 December

Each row was rechecked against this package's own Lean source by reading the
declarations' statements (Claude, 23 December). No Lean file changed, so the
axiom audit and controls of 22 December still apply.

| Result | Was | Now | Reason |
|---|---|---|---|
| Thm 5.2 | Partial (with Cor 5.3) | Not formalized | The named lemmas concern Cor 5.3's product line only. |
| Cor 5.3 | Partial (with Thm 5.2) | Partial, scope stated | Product-phase numerical region only. |
| Lemma 5.4 | Partial | Not formalized | `localNorm_bounds` is a `[0, 1]` scalar bound, not the half-sign bound. |
| Thm 5.7 | Partial via `above_split_table_existence` | Partial via `asymmetric_table_existence` | Wrong ingredient named: that declaration is Lemma 5.11; 5.7 uses Lemma 5.6. |
| Lemma 5.11 | Partial (grouped) | Bundled | `above_split_table_existence` states it exactly. |
| Thm 8.1, Cor 8.2 | Partial | Not formalized | The transport lemmas prove no part of either statement. |
| Prop 8.8 | Partial | Not formalized | The helpers give one vanishing answer, not `m`. |
| Cor 9.6 | Partial (grouped) | Not formalized in this package | Only the remark's example is in Lean. |
| Lemma 9.5 | Partial | Partial, scope stated | Unchanged status; the in-package lemmas cover only real `±1` right sides. |
