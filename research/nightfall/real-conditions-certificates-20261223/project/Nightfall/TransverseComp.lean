import Nightfall.MultiRow
import Nightfall.CalculusOrders

/-!
# The transverse composition law (v3 Theorem 6.7)

Rows `v : Fin n`, row `v` with parameters `σ v`, code coordinates `ι v`, a polynomial code `φ v`
with surjective pullback, and a set `A v`. For a family `H` of alternatives (finite sets of rows)
the union of products is `X = ⋃_{E ∈ H} X_E`, `X_E = {a : a_v ∈ A_v for v ∈ E}`.

`transverse_composition` (**Theorem 6.7**): over an infinite field, for every `r`,
`J_r(X) = ⋂_{E∈H} Σ_{Σ_{v∈E} i_v = r} ∏_{v∈E} J_{v,i_v}` (`tcomp H J r` of `Nightfall.Transverse`).
No affineness is needed.

The inclusion `⊆` is Corollary 4.8 (`obstruction_multi`) applied to each `X_E`, with
`J_i(K^p) = 0` for `i ≥ 1` over an infinite field (`obstruction_univ_eq_bot`). The inclusion `⊇`
lifts through a K-linear section of the pullback: in each row, a section of `Φ_v^*` adapted to the
chain `I(Z_i(Φ_v A_v))`, `i ≤ r` (`exists_chain_section`, one chain, by complements), and their
tensor product on monomials (`tensorSection`), which sends pure tensors to pure tensors.
-/

open MvPolynomial Nightfall.Recoverability Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.Calculus

variable {K : Type} [Field K]

/-! ## A section adapted to one chain -/

theorem exists_chain_section {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (π : M →ₗ[K] N) (hπ : Function.Surjective π) (U : ℕ → Submodule K M)
    (hU : Antitone U) :
    ∀ k, ∃ s : N →ₗ[K] M, (∀ y, π (s y) = y) ∧ ∀ i < k, ∀ y ∈ (U i).map π, s y ∈ U i := by
  intro k
  induction k with
  | zero =>
    obtain ⟨g, hg⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
    exact ⟨g, fun y => by simpa using LinearMap.congr_fun hg y, fun i hi => absurd hi (by omega)⟩
  | succ k ih =>
    obtain ⟨s, hs, hsU⟩ := ih
    set Nk := (U k).map π with hNk
    let f : U k →ₗ[K] Nk := (π.domRestrict (U k)).codRestrict Nk
      (fun x => Submodule.mem_map_of_mem x.2)
    have hf : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
    have hg' : ∀ y : Nk, π ((g y : U k) : M) = y := by
      intro y
      have := congrArg Subtype.val (LinearMap.congr_fun hg y)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [← this]
      rfl
    let lift : Nk →ₗ[K] M := (U k).subtype ∘ₗ g
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl Nk
    let s' : N →ₗ[K] M := LinearMap.ofIsCompl hQ lift (s ∘ₗ Q.subtype)
    have hdec : ∀ y : N, ∃ u ∈ Nk, ∃ q ∈ Q, u + q = y := by
      intro y
      have : y ∈ Nk ⊔ Q := by rw [hQ.sup_eq_top]; trivial
      obtain ⟨u, hu, q, hq, h⟩ := Submodule.mem_sup.mp this
      exact ⟨u, hu, q, hq, h⟩
    have hs'u : ∀ (u : N) (hu : u ∈ Nk), s' u = (g ⟨u, hu⟩ : M) := by
      intro u hu
      have := LinearMap.ofIsCompl_apply_left hQ (φ := lift) (ψ := s ∘ₗ Q.subtype) ⟨u, hu⟩
      simpa [lift] using this
    have hs'q : ∀ (q : N) (hq : q ∈ Q), s' q = s q := by
      intro q hq
      have := LinearMap.ofIsCompl_apply_right hQ (φ := lift) (ψ := s ∘ₗ Q.subtype) ⟨q, hq⟩
      simpa using this
    refine ⟨s', fun y => ?_, fun i hi y hy => ?_⟩
    · obtain ⟨u, hu, q, hq, rfl⟩ := hdec y
      rw [map_add, hs'u u hu, hs'q q hq, map_add, hg' ⟨u, hu⟩, hs q]
    · obtain ⟨u, hu, q, hq, rfl⟩ := hdec y
      rw [map_add, hs'u u hu, hs'q q hq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hNi : Nk ≤ (U i).map π := Submodule.map_mono (hU hlt.le)
        refine Submodule.add_mem _ (hU hlt.le (g ⟨u, hu⟩).2) (hsU i hlt q ?_)
        have : q = (u + q) - u := by abel
        rw [this]
        exact Submodule.sub_mem _ hy (hNi hu)
      · subst heq
        have hq0 : q ∈ Nk := by
          have : q = (u + q) - u := by abel
          rw [this]; exact Submodule.sub_mem _ hy hu
        have : q = 0 := by
          have := hQ.disjoint
          exact (Submodule.disjoint_def.mp this) q hq0 hq
        subst this
        rw [map_zero, add_zero]
        exact (g ⟨u, hu⟩).2

/-! ## The tensor product of row sections -/

section Tensor

variable {n : ℕ} {σ ι : Fin n → Type}

theorem sum_mapDomain_split (m : (Σ v, σ v) →₀ ℕ) :
    ∑ v, Finsupp.mapDomain (Sigma.mk v) (m.split v) = m := by
  classical
  ext ⟨w, y⟩
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single w]
  · rw [Finsupp.mapDomain_apply_of_injective sigma_mk_injective, Finsupp.split_apply]
  · intro v _ hv
    rw [Finsupp.mapDomain_notin_range]
    rintro ⟨x, hx⟩
    exact hv (congrArg Sigma.fst hx)
  · simp

theorem monomial_eq_prod_rowEmb (m : (Σ v, σ v) →₀ ℕ) (c : K) :
    monomial m c = C c * ∏ v, rowEmb (K := K) v (monomial (m.split v) 1) := by
  classical
  have h1 : ∀ v, rowEmb (K := K) (σ := σ) v (monomial (m.split v) 1) =
      monomial (Finsupp.mapDomain (Sigma.mk v) (m.split v)) 1 := fun v => by
    simp [rowEmb, rename_monomial]
  simp_rw [h1]
  rw [← monomial_sum_one, C_mul_monomial, mul_one, sum_mapDomain_split]

/-- The tensor product of row maps, defined on monomials. -/
noncomputable def tensorSection (s : ∀ v, MvPolynomial (σ v) K →ₗ[K] MvPolynomial (ι v) K) :
    MvPolynomial (Σ v, σ v) K →ₗ[K] MvPolynomial (Σ v, ι v) K :=
  (basisMonomials (Σ v, σ v) K).constr K fun m =>
    ∏ v, rowEmb (K := K) v (s v (monomial (m.split v) 1))

theorem tensorSection_monomial (s : ∀ v, MvPolynomial (σ v) K →ₗ[K] MvPolynomial (ι v) K)
    (m : (Σ v, σ v) →₀ ℕ) (c : K) :
    tensorSection s (monomial m c) = c • ∏ v, rowEmb (K := K) v (s v (monomial (m.split v) 1)) := by
  rw [show monomial m c = c • monomial m (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
  congr 1
  have := (basisMonomials (Σ v, σ v) K).constr_basis K
    (fun m => ∏ v, rowEmb (K := K) v (s v (monomial (m.split v) 1))) m
  rw [coe_basisMonomials] at this
  exact this

theorem split_sum_mapDomain (x : ∀ v, σ v →₀ ℕ) (w : Fin n) :
    (∑ v, Finsupp.mapDomain (Sigma.mk v) (x v)).split w = x w := by
  classical
  ext y
  rw [Finsupp.split_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single w]
  · rw [Finsupp.mapDomain_apply_of_injective sigma_mk_injective]
  · intro v _ hv
    rw [Finsupp.mapDomain_notin_range]
    rintro ⟨z, hz⟩
    exact hv (congrArg Sigma.fst hz)
  · simp

/-- Pure tensors go to pure tensors. -/
theorem tensorSection_prod (s : ∀ v, MvPolynomial (σ v) K →ₗ[K] MvPolynomial (ι v) K)
    (g : ∀ v, MvPolynomial (σ v) K) :
    tensorSection s (∏ v, rowEmb (K := K) v (g v)) = ∏ v, rowEmb (K := K) v (s v (g v)) := by
  classical
  have hexp : ∀ v, g v = ∑ m ∈ (g v).support, monomial m ((g v).coeff m) := fun v =>
    (g v).as_sum
  have lhs : (∏ v, rowEmb (K := K) v (g v)) = ∑ x ∈ Fintype.piFinset fun v => (g v).support,
      ∏ v, rowEmb (K := K) v (monomial (x v) ((g v).coeff (x v))) := by
    conv_lhs => arg 2; ext v; rw [hexp v, map_sum]
    rw [Finset.prod_univ_sum]
  have rhs : (∏ v, rowEmb (K := K) v (s v (g v))) = ∑ x ∈ Fintype.piFinset fun v => (g v).support,
      ∏ v, rowEmb (K := K) v (s v (monomial (x v) ((g v).coeff (x v)))) := by
    conv_lhs => arg 2; ext v; rw [hexp v, map_sum, map_sum]
    rw [Finset.prod_univ_sum]
  rw [lhs, rhs, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hmon : ∏ v, rowEmb (K := K) v (monomial (x v) ((g v).coeff (x v))) =
      monomial (∑ v, Finsupp.mapDomain (Sigma.mk v) (x v)) (∏ v, (g v).coeff (x v)) := by
    simp only [rowEmb, rename_monomial]
    rw [monomial_sum_index]
    have hcm : ∀ v, monomial (Finsupp.mapDomain (Sigma.mk v) (x v)) ((g v).coeff (x v)) =
        C ((g v).coeff (x v)) * monomial (Finsupp.mapDomain (Sigma.mk v) (x v)) (1 : K) := by
      intro v; rw [C_mul_monomial, mul_one]
    simp_rw [hcm]
    rw [Finset.prod_mul_distrib, ← map_prod]
  rw [hmon, tensorSection_monomial]
  simp_rw [split_sum_mapDomain]
  have hc : ∀ v, rowEmb (K := K) v (s v (monomial (x v) ((g v).coeff (x v)))) =
      C ((g v).coeff (x v)) * rowEmb (K := K) v (s v (monomial (x v) 1)) := by
    intro v
    rw [show monomial (x v) ((g v).coeff (x v)) =
      (g v).coeff (x v) • monomial (x v) (1 : K) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul, smul_eq_C_mul]
  simp_rw [hc]
  rw [Finset.prod_mul_distrib, ← map_prod, smul_eq_C_mul]

end Tensor

/-! ## Theorem 6.7 -/

section Main

variable [DecidableEq K] {n : ℕ} {σ ι : Fin n → Type} [∀ v, Fintype (ι v)]

/-- Row sets of the alternative `E`: `A v` on `E`, everything off `E`. -/
def altSet (A : ∀ v, Set (σ v → K)) (E : Finset (Fin n)) : ∀ v, Set (σ v → K) :=
  fun v => if v ∈ E then A v else Set.univ

/-- `X = Z(H, A) = ⋃_{E ∈ H} X_E`. -/
def transSet (H : Finset (Finset (Fin n))) (A : ∀ v, Set (σ v → K)) : Set ((Σ v, σ v) → K) :=
  ⋃ E ∈ H, piProd (altSet A E)

omit [∀ v, Fintype (ι v)] in
theorem aeval_multiCode_rowEmb (φ : ∀ v, ι v → MvPolynomial (σ v) K) (v : Fin n) :
    (aeval (multiCode φ)).comp (rowEmb (K := K) (σ := ι) v) = (rowEmb v).comp (aeval (φ v)) := by
  apply MvPolynomial.algHom_ext; intro j; simp [rowEmb, multiCode]

theorem obstruction_mono_set {τ κ : Type} [Fintype κ] (φ : κ → MvPolynomial τ K)
    {Y X : Set (τ → K)} (h : Y ⊆ X) (r : ℕ) : obstruction φ X r ≤ obstruction φ Y r :=
  Ideal.map_mono (vanishingIdeal_antitone (editChain_mono_set (Set.image_mono h) r))

/-- Over an infinite field, `J_i(K^p) = 0` for `i ≥ 1`. -/
theorem obstruction_univ_eq_bot [Infinite K] {τ κ : Type} [Fintype κ] (φ : κ → MvPolynomial τ K)
    {i : ℕ} (hi : 1 ≤ i) : obstruction φ Set.univ i = ⊥ := by
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
  rw [eq_bot_iff, obstruction, Ideal.map_le_iff_le_comap]
  intro F hF
  rw [Ideal.mem_comap, Ideal.mem_bot]
  refine MvPolynomial.funext fun a => ?_
  rw [map_zero, ← eval_encode]
  refine (mem_vanishingIdeal _ _).mp hF _ ⟨encode φ a, ⟨a, Set.mem_univ _, rfl⟩, ?_⟩
  simp [hamming]

theorem multiConv_alt_le [Infinite K] (φ : ∀ v, ι v → MvPolynomial (σ v) K)
    (A : ∀ v, Set (σ v → K)) (E : Finset (Fin n)) (r : ℕ) :
    multiConv (fun v => obstruction (φ v) (altSet A E v)) r ≤
      tcompE E (fun v => obstruction (φ v) (A v)) r := by
  classical
  refine iSup₂_le fun f hf => ?_
  by_cases hw : ∃ w, w ∉ E ∧ 1 ≤ f w
  · obtain ⟨w, hwE, hw1⟩ := hw
    have h0 : Ideal.map (rowEmb (K := K) w) (obstruction (φ w) (altSet A E w) (f w)) = 0 := by
      rw [altSet, if_neg hwE, obstruction_univ_eq_bot _ hw1, Ideal.map_bot, Ideal.zero_eq_bot]
    rw [Finset.prod_eq_zero (Finset.mem_univ w) h0]
    exact bot_le
  · simp only [not_exists, not_and, not_le] at hw
    have hoff : ∀ w, w ∉ E → f w = 0 := fun w hwE => by have := hw w hwE; omega
    have hsum : ∑ v ∈ E, f v = r := by
      rw [← hf, ← Finset.sum_subset (Finset.subset_univ E)]
      intro w _ hwE; exact hoff w hwE
    refine le_trans ?_ (le_iSup₂ (f := fun (i : Fin n → ℕ) (_ : ∑ v ∈ E, i v = r) =>
      ∏ v ∈ E, Ideal.map (emb (K := K) (σ := σ) v) (obstruction (φ v) (A v) (i v))) f hsum)
    rw [← Finset.prod_mul_prod_compl E]
    refine le_trans Ideal.mul_le_left ?_
    refine le_of_eq (Finset.prod_congr rfl fun v hv => ?_)
    simp only [altSet, if_pos hv]
    rfl

/-- Pure tensors of row certificates vanish on the edit chain of `X_E`. -/
theorem prod_mem_vanishingIdeal_alt (φ : ∀ v, ι v → MvPolynomial (σ v) K)
    (A : ∀ v, Set (σ v → K)) (E : Finset (Fin n)) {r : ℕ} (i : Fin n → ℕ)
    (hi : ∑ v ∈ E, i v = r) (h : ∀ v, MvPolynomial (ι v) K)
    (hh : ∀ v ∈ E, h v ∈ vanishingIdeal (editChain (encode (φ v) '' A v) (i v))) :
    ∏ v, rowEmb (K := K) v (h v) ∈
      vanishingIdeal (editChain (encode (multiCode φ) '' piProd (altSet A E)) r) := by
  classical
  rw [mem_vanishingIdeal]
  intro z hz
  cases r with
  | zero => exact absurd hz (Set.notMem_empty z)
  | succ t =>
    obtain ⟨y, ⟨a, ha, rfl⟩, hd⟩ := hz
    let zr : ∀ v, ι v → K := fun v j => z ⟨v, j⟩
    let ar : ∀ v, σ v → K := fun v x => a ⟨v, x⟩
    have henc : ∀ v, (fun j => encode (multiCode φ) a ⟨v, j⟩) = encode (φ v) (ar v) := by
      intro v; funext j; simp [encode, multiCode, rowEmb, eval_rename, ar, Function.comp_def]
    have hham : hamming z (encode (multiCode φ) a) =
        ∑ v, hamming (zr v) (encode (φ v) (ar v)) := by
      unfold hamming
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← henc v]
    obtain ⟨v, hvE, hlt⟩ : ∃ v ∈ E, hamming (zr v) (encode (φ v) (ar v)) < i v := by
      by_contra hn
      simp only [not_exists, not_and, not_lt] at hn
      have h1 : ∑ v ∈ E, i v ≤ ∑ v ∈ E, hamming (zr v) (encode (φ v) (ar v)) :=
        Finset.sum_le_sum hn
      have h2 : ∑ v ∈ E, hamming (zr v) (encode (φ v) (ar v)) ≤
          ∑ v, hamming (zr v) (encode (φ v) (ar v)) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ E)
      omega
    have hzv : zr v ∈ editChain (encode (φ v) '' A v) (i v) := by
      obtain ⟨u, hu⟩ : ∃ u, i v = u + 1 := ⟨i v - 1, by omega⟩
      rw [hu]
      refine ⟨encode (φ v) (ar v), ⟨ar v, ?_, rfl⟩, by omega⟩
      have := ha v
      simpa [altSet, hvE] using this
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [rowEmb, eval_rename]
    exact (mem_vanishingIdeal _ _).mp (hh v hvE) _ hzv

/-- **Theorem 6.7 (transverse composition law).** Over an infinite field, for polynomial codes
with surjective pullbacks, `J_r(X) = ⋂_{E∈H} Σ_{Σ_{v∈E} i_v = r} ∏_{v∈E} J_{v,i_v}`. -/
theorem transverse_composition [Infinite K] (φ : ∀ v, ι v → MvPolynomial (σ v) K)
    (hφ : ∀ v, Function.Surjective (aeval (R := K) (φ v))) (A : ∀ v, Set (σ v → K))
    (H : Finset (Finset (Fin n))) (r : ℕ) :
    obstruction (multiCode φ) (transSet H A) r = tcomp H (fun v => obstruction (φ v) (A v)) r := by
  classical
  apply le_antisymm
  · refine le_iInf₂ fun E hE => ?_
    refine le_trans (obstruction_mono_set _ (Set.subset_biUnion_of_mem (u := fun E =>
      piProd (altSet A E)) hE) r) ?_
    rw [obstruction_multi]
    exact multiConv_alt_le φ A E r
  · -- row sections adapted to the row chains
    have hsec : ∀ v, ∃ s : MvPolynomial (σ v) K →ₗ[K] MvPolynomial (ι v) K,
        (∀ y, aeval (φ v) (s y) = y) ∧ ∀ i ≤ r, ∀ y ∈ obstruction (φ v) (A v) i,
          s y ∈ vanishingIdeal (editChain (encode (φ v) '' A v) i) := by
      intro v
      obtain ⟨s, hs, hsU⟩ := exists_chain_section (K := K) (aeval (R := K) (φ v)).toLinearMap (hφ v)
        (fun i => (vanishingIdeal (editChain (encode (φ v) '' A v) i)).restrictScalars K)
        (fun i j hij => vanishingIdeal_antitone (editChain_mono _ hij)) (r + 1)
      refine ⟨s, hs, fun i hi y hy => hsU i (by omega) y ?_⟩
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (hφ v)).mp hy
      exact ⟨x, hx, rfl⟩
    choose s hs hsU using hsec
    set S := tensorSection (K := K) s with hS
    -- the section inverts the pullback
    have hinv : ∀ f, aeval (multiCode φ) (S f) = f := by
      intro f
      have : (aeval (multiCode φ)).toLinearMap ∘ₗ S = LinearMap.id := by
        apply (basisMonomials (Σ v, σ v) K).ext
        intro m
        simp only [coe_basisMonomials, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          LinearMap.id_apply, hS, tensorSection_monomial, one_smul, map_prod]
        conv_rhs => rw [monomial_eq_prod_rowEmb (K := K) m 1, map_one, one_mul]
        refine Finset.prod_congr rfl fun v _ => ?_
        have := congrArg (fun F => F (s v (monomial (m.split v) 1))) (aeval_multiCode_rowEmb φ v)
        simp only [AlgHom.comp_apply] at this
        rw [this, hs]
      exact LinearMap.congr_fun this f
    -- pure tensors
    have hpure : ∀ E ∈ H, ∀ (i : Fin n → ℕ), ∑ v ∈ E, i v = r → ∀ g : ∀ v, MvPolynomial (σ v) K,
        (∀ v ∈ E, g v ∈ obstruction (φ v) (A v) (i v)) →
        S (∏ v, rowEmb (K := K) v (g v)) ∈
          vanishingIdeal (editChain (encode (multiCode φ) '' piProd (altSet A E)) r) := by
      intro E _ i hi g hg
      rw [hS, tensorSection_prod]
      refine prod_mem_vanishingIdeal_alt φ A E i hi _ fun v hv => hsU v (i v) ?_ _ (hg v hv)
      rw [← hi]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
    -- the components
    have hcomp : ∀ E ∈ H, ∀ x ∈ tcompE E (fun v => obstruction (φ v) (A v)) r,
        S x ∈ vanishingIdeal (editChain (encode (multiCode φ) '' piProd (altSet A E)) r) := by
      intro E hE x hx
      set IE := vanishingIdeal (editChain (encode (multiCode φ) '' piProd (altSet A E)) r)
      refine Submodule.iSup_induction (motive := fun x => S x ∈ IE) _ hx (fun i x hx => ?_)
        (by simp) (fun x y hx hy => by simp only [map_add]; exact IE.add_mem hx hy)
      refine Submodule.iSup_induction (motive := fun x => S x ∈ IE) _ hx (fun hi x hx => ?_)
        (by simp) (fun x y hx hy => by simp only [map_add]; exact IE.add_mem hx hy)
      -- the product of extended row ideals lies in the span of pure tensors
      let P : Set (MvPolynomial (Σ v, σ v) K) := {p | ∃ g : ∀ v, MvPolynomial (σ v) K,
        (∀ v ∈ E, g v ∈ obstruction (φ v) (A v) (i v)) ∧ p = ∏ v, rowEmb (K := K) v (g v)}
      have hspan : ∀ t : Finset (Fin n), t ⊆ E →
          ∏ v ∈ t, Ideal.map (emb (K := K) (σ := σ) v) (obstruction (φ v) (A v) (i v)) ≤
            Ideal.span {p | ∃ g : ∀ v, MvPolynomial (σ v) K,
              (∀ v ∈ t, g v ∈ obstruction (φ v) (A v) (i v)) ∧ p = ∏ v, rowEmb (K := K) v (g v)} := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro _
          rw [Finset.prod_empty, Ideal.one_eq_top, ← Ideal.span_singleton_one]
          refine Ideal.span_mono ?_
          rintro _ rfl
          exact ⟨fun _ => 1, fun v hv => absurd hv (Finset.notMem_empty v), by simp⟩
        | insert a t hat ih =>
          intro hsub
          rw [Finset.prod_insert hat]
          refine le_trans (Ideal.mul_mono (le_refl _) (ih (fun x hx => hsub
            (Finset.mem_insert_of_mem hx)))) ?_
          rw [Ideal.map, Ideal.span_mul_span]
          refine Ideal.span_mono ?_
          rintro _ ⟨_, ⟨j, hj, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩
          refine ⟨Function.update g a (j * g a), fun v hv => ?_, ?_⟩
          · by_cases hva : v = a
            · subst hva; rw [Function.update_self]
              exact Ideal.mul_mem_right _ _ hj
            · rw [Function.update_of_ne hva]
              exact hg v ((Finset.mem_insert.mp hv).resolve_left hva)
          · have hF : (fun v => rowEmb (K := K) v (Function.update g a (j * g a) v)) =
                Function.update (fun v => rowEmb (K := K) v (g v)) a
                  (emb (K := K) (σ := σ) a j * rowEmb (K := K) a (g a)) := by
              funext v
              by_cases hva : v = a
              · subst hva; simp [map_mul, emb, rowEmb]
              · simp [Function.update_of_ne hva]
            simp only at hF ⊢
            rw [hF, Finset.prod_update_of_mem (Finset.mem_univ a),
              ← Finset.mul_prod_erase Finset.univ (fun v => rowEmb (K := K) v (g v))
                (Finset.mem_univ a), mul_assoc, Finset.sdiff_singleton_eq_erase]
      have hP : ∀ y ∈ Ideal.span P, S y ∈ IE := by
        intro y hy
        have key : ∀ y ∈ Ideal.span P, ∀ q : MvPolynomial (Σ v, σ v) K, S (q * y) ∈ IE := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem p hp =>
            obtain ⟨g, hg, rfl⟩ := hp
            intro q
            induction q using MvPolynomial.induction_on' with
            | monomial u c =>
              rw [monomial_eq_prod_rowEmb (K := K) u c, mul_assoc, ← Finset.prod_mul_distrib]
              simp_rw [← map_mul]
              rw [← smul_eq_C_mul, map_smul]
              refine IE.smul_of_tower_mem c (hpure E hE i hi _ fun v hv => ?_)
              exact Ideal.mul_mem_left _ _ (hg v hv)
            | add q₁ q₂ h₁ h₂ => rw [add_mul, map_add]; exact IE.add_mem h₁ h₂
          | zero => intro q; simp
          | add x y _ _ hx hy => intro q; rw [mul_add, map_add]; exact IE.add_mem (hx q) (hy q)
          | smul a x _ hx => intro q; rw [smul_eq_mul, ← mul_assoc]; exact hx (q * a)
        have := key y hy 1
        rwa [one_mul] at this
      exact hP x (hspan E le_rfl hx)
    -- assemble
    intro f hf
    have hmem : S f ∈ vanishingIdeal (editChain (encode (multiCode φ) '' transSet H A) r) := by
      rw [mem_vanishingIdeal]
      intro z hz
      cases r with
      | zero => exact absurd hz (Set.notMem_empty z)
      | succ t =>
        obtain ⟨y, ⟨a, ha, rfl⟩, hd⟩ := hz
        simp only [transSet, Set.mem_iUnion] at ha
        obtain ⟨E, hE, haE⟩ := ha
        have hfE : f ∈ tcompE E (fun v => obstruction (φ v) (A v)) (t + 1) :=
          (Ideal.mem_iInf.mp ((Ideal.mem_iInf.mp hf) E)) hE
        exact (mem_vanishingIdeal _ _).mp (hcomp E hE f hfE) z ⟨_, ⟨a, haE, rfl⟩, hd⟩
    rw [← hinv f]
    exact Ideal.mem_map_of_mem _ hmem

/-- **Theorem 6.9 (transverse saturation), full form.** Characteristic zero, affine codes with
surjective pullbacks, every `A_v` nonempty with `I(A_v) ≠ 0`, `H` an antichain. Then
`J_r(X) = ⋂_{E∈H} Σ_{Σ i_v = r} ∏_{v∈E} I(A_v)^⟨i_v⟩` iff (a) every row of an alternative with at
least two rows is saturated at every `i ≤ r`, and (b) every singleton alternative is saturated at
`r`. -/
theorem transverse_saturation [CharZero K] {p : Fin n → ℕ}
    (φ : ∀ v, ι v → MvPolynomial (Fin (p v)) K) (hφ : ∀ v, IsAffineCode (φ v))
    (hsurj : ∀ v, Function.Surjective (aeval (R := K) (φ v))) (A : ∀ v, Set (Fin (p v) → K))
    (hA : ∀ v, (A v).Nonempty) (hI : ∀ v, vanishingIdeal (A v) ≠ ⊥) (H : Finset (Finset (Fin n)))
    (hanti : ∀ E ∈ H, ∀ E' ∈ H, E ⊆ E' → E = E') (r : ℕ) :
    obstruction (multiCode φ) (transSet H A) r = tcomp H (fun v => diffPow (A v)) r ↔
      (∀ E ∈ H, 2 ≤ E.card → ∀ v ∈ E, ∀ i ≤ r, obstruction (φ v) (A v) i = diffPow (A v) i) ∧
        (∀ v, {v} ∈ H → obstruction (φ v) (A v) r = diffPow (A v) r) := by
  rw [transverse_composition φ hsurj A H r]
  exact transverse_saturation_codes φ hφ A hA hI H hanti r

/-- The inclusion of Theorem 6.9: `J_r(X) ⊆ ⋂_{E∈H} Σ ∏ I(A_v)^⟨i_v⟩`. -/
theorem transverse_le_diffPow [CharZero K] {p : Fin n → ℕ}
    (φ : ∀ v, ι v → MvPolynomial (Fin (p v)) K) (hφ : ∀ v, IsAffineCode (φ v))
    (hsurj : ∀ v, Function.Surjective (aeval (R := K) (φ v))) (A : ∀ v, Set (Fin (p v) → K))
    (H : Finset (Finset (Fin n))) (r : ℕ) :
    obstruction (multiCode φ) (transSet H A) r ≤ tcomp H (fun v => diffPow (A v)) r := by
  rw [transverse_composition φ hsurj A H r]
  exact transverse_le_codes φ hφ A H r

/-- **Theorem 6.9, any infinite field, under (REG) for every row.** -/
theorem transverse_saturation_reg [Infinite K] {p : Fin n → ℕ}
    (φ : ∀ v, ι v → MvPolynomial (Fin (p v)) K) (hφ : ∀ v, IsAffineCode (φ v))
    (hsurj : ∀ v, Function.Surjective (aeval (R := K) (φ v))) (A : ∀ v, Set (Fin (p v) → K))
    (hR : ∀ v, REGProp (A v)) (H : Finset (Finset (Fin n)))
    (hanti : ∀ E ∈ H, ∀ E' ∈ H, E ⊆ E' → E = E') (r : ℕ) :
    obstruction (multiCode φ) (transSet H A) r = tcomp H (fun v => diffPow (A v)) r ↔
      (∀ E ∈ H, 2 ≤ E.card → ∀ v ∈ E, ∀ i ≤ r, obstruction (φ v) (A v) i = diffPow (A v) i) ∧
        (∀ v, {v} ∈ H → obstruction (φ v) (A v) r = diffPow (A v) r) := by
  rw [transverse_composition φ hsurj A H r]
  exact transverse_saturation_codes_reg φ hφ A hR H hanti r

end Main

end Nightfall.Calculus
