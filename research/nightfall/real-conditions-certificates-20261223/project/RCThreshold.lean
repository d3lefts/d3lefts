import RCDual
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The defect decomposition, order monotonicity and the threshold `τ` -/

open scoped TensorProduct
open MvPolynomial Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

variable {K : Type} [Field K] [DecidableEq K] {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
  [DecidableEq ι]

section Distance

theorem dRel_le {Φ : (σ → K) →ₗ[K] (ι → K)} {W : Submodule K (σ → K)} {x : σ → K}
    (hx : x ∉ W) : dRel Φ W ≤ weight (Φ x) :=
  Nat.sInf_le ⟨x, hx, rfl⟩

theorem exists_dRel (Φ : (σ → K) →ₗ[K] (ι → K)) {W : Submodule K (σ → K)} (hW : W ≠ ⊤) :
    ∃ x, x ∉ W ∧ weight (Φ x) = dRel Φ W := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ W := by
    by_contra h
    push Not at h
    exact hW (Submodule.eq_top_iff'.mpr h)
  exact Nat.sInf_mem (s := {w | ∃ x, x ∉ W ∧ weight (Φ x) = w}) ⟨_, x, hx, rfl⟩

theorem mem_of_mem_editSet {Φ : (σ → K) →ₗ[K] (ι → K)} {W : Submodule K (σ → K)} {r : ℕ}
    (hr : r ≤ dRel Φ W) {x : σ → K} (hx : Φ x ∈ editSet (wordSpace Φ W) r) : x ∈ W := by
  obtain ⟨S, hS, hz⟩ := mem_editSet.mp hx
  obtain ⟨_, ⟨w, hw, rfl⟩, e, he, hsum⟩ := Submodule.mem_sup.mp hz
  by_contra hxW
  have hne : x - w ∉ W := fun h => hxW (by simpa using W.add_mem h hw)
  have h1 := dRel_le (Φ := Φ) hne
  have he' : Φ (x - w) = e := by rw [map_sub, ← hsum, add_sub_cancel_left]
  have h2 : weight (Φ (x - w)) ≤ S.card := weight_le_iff.mpr ⟨S, le_refl _, by rw [he']; exact he⟩
  omega

theorem mem_editSet_of_mem {Φ : (σ → K) →ₗ[K] (ι → K)} {W : Submodule K (σ → K)} {r : ℕ}
    (hr : 1 ≤ r) {x : σ → K} (hx : x ∈ W) : Φ x ∈ editSet (wordSpace Φ W) r :=
  mem_editSet.mpr ⟨∅, by rw [Finset.card_empty]; omega, Submodule.mem_sup_left ⟨x, hx, rfl⟩⟩

theorem mem_editSet_of_weight {Φ : (σ → K) →ₗ[K] (ι → K)} {W : Submodule K (σ → K)} {r : ℕ}
    {x : σ → K} (hx : weight (Φ x) < r) : Φ x ∈ editSet (wordSpace Φ W) r := by
  obtain ⟨S, hS, hz⟩ := weight_le_iff.mp (le_refl (weight (Φ x)))
  exact mem_editSet.mpr ⟨S, lt_of_le_of_lt hS hx, Submodule.mem_sup_right hz⟩

/-- `N_r = Φ⁻¹(Z_r)` equals `W` exactly for `1 ≤ r ≤ d_rel`. -/
theorem preimage_editSet_eq_iff (Φ : (σ → K) →ₗ[K] (ι → K)) {W : Submodule K (σ → K)}
    (hW : W ≠ ⊤) {r : ℕ} (hr : 1 ≤ r) :
    Φ ⁻¹' editSet (wordSpace Φ W) r = (W : Set (σ → K)) ↔ r ≤ dRel Φ W := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨x, hx, hw⟩ := exists_dRel Φ hW
    have : x ∈ Φ ⁻¹' editSet (wordSpace Φ W) r :=
      mem_editSet_of_weight (by rw [hw]; exact not_le.mp hlt)
    rw [h] at this
    exact hx this
  · intro h
    ext x
    exact ⟨fun hx => mem_of_mem_editSet h hx, fun hx => mem_editSet_of_mem hr hx⟩

end Distance

section Restriction

variable [Infinite K]

/-- **Lemma 3.1(a), one subspace.** Restriction to the code sends the ideal of a subspace of
words to the ideal of its preimage. -/
theorem map_idealOf {Φ : (σ → K) →ₗ[K] (ι → K)} (hΦ : Function.Injective Φ)
    (Y : Submodule K (ι → K)) :
    Ideal.map (aeval (coordForm Φ)) (idealOf Y) = idealOf (Y.comap Φ) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, mem_idealOf]
    intro w hw
    rw [eval_aeval_coordForm]
    exact (mem_idealOf Y F).mp hF _ hw
  · rw [idealOf_eq_span (Y.comap Φ), Ideal.span_le]
    rintro _ ⟨lam, hlam, rfl⟩
    have hker : LinearMap.ker (Y.mkQ.comp Φ) = Y.comap Φ := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    have h1 : lam ∈ (LinearMap.ker (Y.mkQ.comp Φ)).dualAnnihilator := by
      rw [hker]
      exact (Submodule.mem_dualAnnihilator _).mpr hlam
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h1
    obtain ⟨m, hm⟩ := h1
    have hf : linForm lam = aeval (coordForm Φ) (linForm (m.comp Y.mkQ)) := by
      apply MvPolynomial.funext
      intro a
      rw [eval_aeval_coordForm, eval_linForm, eval_linForm, ← hm]
      rfl
    rw [hf]
    refine Ideal.mem_map_of_mem _ ((mem_idealOf Y _).mpr fun w hw => ?_)
    rw [eval_linForm, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero Y).mpr hw, map_zero]

/-- The intersection of the restricted ideals over the edit supports. -/
noncomputable def restrictedInter (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K))
    (r : ℕ) : Ideal (MvPolynomial σ K) :=
  ⨅ S : {S : Finset ι // S.card < r},
    Ideal.map (aeval (coordForm Φ)) (idealOf (wordSpace Φ W ⊔ siteSpace K S.1))

/-- **Lemma 3.1(a).** The intersection of the restricted ideals is the ideal of `N_r`. -/
theorem restrictedInter_eq {Φ : (σ → K) →ₗ[K] (ι → K)} (hΦ : Function.Injective Φ)
    (W : Submodule K (σ → K)) (r : ℕ) :
    restrictedInter Φ W r =
      Recoverability.vanishingIdeal (Φ ⁻¹' editSet (wordSpace Φ W) r) := by
  unfold restrictedInter editSet
  rw [Set.preimage_iUnion, Recoverability.vanishingIdeal_union]
  exact iInf_congr fun S => map_idealOf hΦ _

theorem restrictedInter_eq_idealOf {Φ : (σ → K) →ₗ[K] (ι → K)} (hΦ : Function.Injective Φ)
    {W : Submodule K (σ → K)} (hW : W ≠ ⊤) {r : ℕ} (hr : 1 ≤ r) (hd : r ≤ dRel Φ W) :
    restrictedInter Φ W r = idealOf W := by
  rw [restrictedInter_eq hΦ, (preimage_editSet_eq_iff Φ hW hr).mpr hd]
  rfl

/-- **Theorem 3.2(1).** Above the relative distance the certificate ideal is not `I(W)^r`. -/
theorem certIdeal_ne_of_collision (Φ : (σ → K) →ₗ[K] (ι → K)) {W : Submodule K (σ → K)}
    (hW : W ≠ ⊤) {r : ℕ} (hr : dRel Φ W < r) : certIdeal Φ W r ≠ idealOf W ^ r := by
  obtain ⟨x, hx, hw⟩ := exists_dRel Φ hW
  have hz : Φ x ∈ editSet (wordSpace Φ W) r := mem_editSet_of_weight (by rw [hw]; exact hr)
  obtain ⟨lam, hne, hlam⟩ := Submodule.exists_le_ker_of_notMem hx
  intro h
  have h1 : linForm lam ^ r ∈ idealOf W ^ r := by
    refine Ideal.pow_mem_pow ((mem_idealOf W _).mpr fun w hw => ?_) r
    rw [eval_linForm]
    exact hlam hw
  rw [← h, certIdeal_eq] at h1
  have hle : Ideal.map (aeval (coordForm Φ))
      (Recoverability.vanishingIdeal (editSet (wordSpace Φ W) r)) ≤ RingHom.ker (eval x) := by
    rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, RingHom.mem_ker, eval_aeval_coordForm]
    exact (Recoverability.mem_vanishingIdeal _ _).mp hF _ hz
  have h2 := hle h1
  rw [RingHom.mem_ker, map_pow, eval_linForm] at h2
  exact hne ((pow_eq_zero_iff (by omega)).mp h2)

end Restriction

section Monotone

/-- The derivation in the direction `w`. -/
noncomputable def dirDeriv {τ : Type} (w : τ → K) :
    Derivation K (MvPolynomial τ K) (MvPolynomial τ K) :=
  mkDerivation K fun i => C (w i)

theorem dirDeriv_X {τ : Type} (w : τ → K) (i : τ) : dirDeriv w (X i) = C (w i) :=
  mkDerivation_X K _ i

theorem dirDeriv_apply (w : ι → K) (F : MvPolynomial ι K) :
    dirDeriv w F = ∑ i, C (w i) * pderiv i F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [← algebraMap_eq, Derivation.map_algebraMap]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [Derivation.map_algebraMap, mul_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ, mul_add, Finset.sum_add_distrib]
  | mul_X P k hP =>
    have h : ∑ i, C (w i) * pderiv i (P * X k) =
        P * (∑ i, C (w i) * pderiv i (X k)) + X k * ∑ i, C (w i) * pderiv i P := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    have h2 : ∑ i, C (w i) * pderiv i (X k : MvPolynomial ι K) = C (w k) := by
      rw [Finset.sum_eq_single k]
      · rw [pderiv_X_self, mul_one]
      · intro i _ hi
        rw [pderiv_X_of_ne (Ne.symm hi), mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [h, h2, ← hP, Derivation.leibniz, dirDeriv_X, smul_eq_mul, smul_eq_mul]

/-- The restriction of `F` to the line through `z` in the direction of the site `i`. -/
noncomputable def lineRestrict (z : ι → K) (i : ι) : MvPolynomial ι K →ₐ[K] Polynomial K :=
  aeval fun k => Polynomial.C (z k) + if k = i then Polynomial.X else 0

theorem lineRestrict_eval (z : ι → K) (i : ι) (t : K) (F : MvPolynomial ι K) :
    (lineRestrict z i F).eval t = eval (z + Pi.single i t) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [lineRestrict]
  | add P Q hP hQ => rw [map_add, Polynomial.eval_add, hP, hQ, map_add]
  | mul_X P k hP =>
    rw [map_mul, Polynomial.eval_mul, hP, map_mul]
    congr 1
    by_cases h : k = i
    · subst h
      simp [lineRestrict]
    · simp [lineRestrict, h]

theorem derivative_lineRestrict (z : ι → K) (i : ι) (F : MvPolynomial ι K) :
    Polynomial.derivative (lineRestrict z i F) = lineRestrict z i (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [lineRestrict]
  | add P Q hP hQ => rw [map_add, Polynomial.derivative_add, hP, hQ, map_add, map_add]
  | mul_X P k hP =>
    rw [map_mul, Polynomial.derivative_mul, hP, Derivation.leibniz, map_add, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul]
    by_cases h : k = i
    · subst h
      simp [lineRestrict]
      ring
    · simp [lineRestrict, h, pderiv_X, Pi.single_apply]
      ring

variable [Infinite K]

/-- Differentiating in a site direction costs one edit. -/
theorem pderiv_mem (U : Submodule K (ι → K)) (r : ℕ) (i : ι) {F : MvPolynomial ι K}
    (hF : F ∈ Recoverability.vanishingIdeal (editSet U (r + 1))) :
    pderiv i F ∈ Recoverability.vanishingIdeal (editSet U r) := by
  rw [Recoverability.mem_vanishingIdeal] at hF ⊢
  intro z hz
  obtain ⟨S, hS, hzS⟩ := mem_editSet.mp hz
  have h0 : lineRestrict z i F = 0 := by
    apply Polynomial.funext
    intro t
    rw [lineRestrict_eval, Polynomial.eval_zero]
    refine hF _ (mem_editSet.mpr ⟨insert i S,
      lt_of_le_of_lt (Finset.card_insert_le i S) (by omega), ?_⟩)
    have hle : U ⊔ siteSpace K S ≤ U ⊔ siteSpace K (insert i S) :=
      sup_le_sup_left (fun y hy j hj => hy j fun h => hj (Finset.mem_insert_of_mem h)) U
    refine Submodule.add_mem _ (hle hzS) (Submodule.mem_sup_right fun j hj => ?_)
    exact Pi.single_eq_of_ne (fun h => hj (by rw [h]; exact Finset.mem_insert_self i S)) _
  have h1 := derivative_lineRestrict z i F
  rw [h0, Polynomial.derivative_zero] at h1
  have h2 := lineRestrict_eval z i 0 (pderiv i F)
  rw [← h1, Polynomial.eval_zero, Pi.single_zero, add_zero] at h2
  exact h2.symm

theorem dirDeriv_aeval (Φ : (σ → K) →ₗ[K] (ι → K)) (w : σ → K) (F : MvPolynomial ι K) :
    dirDeriv w (aeval (coordForm Φ) F) = aeval (coordForm Φ) (dirDeriv (Φ w) F) := by
  have hcoord : ∀ i, dirDeriv w (coordForm Φ i) = C (Φ w i) := by
    intro i
    have h : ∀ k, dirDeriv w (C (Φ (Pi.single k 1) i) * X k) =
        C (Φ (Pi.single k 1) i * w k) := by
      intro k
      rw [Derivation.leibniz, dirDeriv_X, ← algebraMap_eq, Derivation.map_algebraMap, smul_zero,
        add_zero, smul_eq_mul, map_mul]
    have hw : Φ w i = ∑ k, Φ (Pi.single k 1) i * w k := by
      conv_lhs => rw [vec_expand w, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hsum : coordForm Φ i = ∑ k, C (Φ (Pi.single k 1) i) * X k := rfl
    rw [hsum, map_sum, hw, map_sum]
    exact Finset.sum_congr rfl fun k _ => h k
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [← algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap,
      map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    rw [map_mul, aeval_X, Derivation.leibniz, hP, hcoord, Derivation.leibniz, dirDeriv_X]
    simp only [smul_eq_mul, map_add, map_mul, aeval_X, aeval_C, algebraMap_eq]

/-- Differentiation lowers the order of a certificate by at most one. -/
theorem dirDeriv_mem_certIdeal {Φ : (σ → K) →ₗ[K] (ι → K)} (hΦ : Function.Injective Φ)
    (W : Submodule K (σ → K)) (r : ℕ) (w : σ → K) {f : MvPolynomial σ K}
    (hf : f ∈ certIdeal Φ W (r + 1)) : dirDeriv w f ∈ certIdeal Φ W r := by
  rw [certIdeal_eq] at hf ⊢
  obtain ⟨F, hF, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (aeval_coordForm_surjective hΦ)).mp hf
  rw [dirDeriv_aeval]
  refine Ideal.mem_map_of_mem _ ?_
  rw [dirDeriv_apply]
  refine Ideal.sum_mem _ fun i _ => ?_
  exact Ideal.mul_mem_left _ _ (pderiv_mem _ r i hF)

theorem linForm_sum {T : Type} (s : Finset T) (lam : T → (σ → K) →ₗ[K] K) :
    ∑ i ∈ s, linForm (lam i) = linForm (∑ i ∈ s, lam i) := by
  apply MvPolynomial.funext
  intro a
  rw [map_sum, eval_linForm, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => eval_linForm _ a

/-- **Proposition 3.4 (order monotonicity)**, when `(r+1)!` is invertible. -/
theorem saturated_of_succ {Φ : (σ → K) →ₗ[K] (ι → K)} (hΦ : Function.Injective Φ)
    (W : Submodule K (σ → K)) {r : ℕ} (hr : ((r + 1).factorial : K) ≠ 0)
    (h : certIdeal Φ W (r + 1) = idealOf W ^ (r + 1)) :
    certIdeal Φ W r = idealOf W ^ r := by
  rw [Nat.factorial_succ, Nat.cast_mul] at hr
  have hr1 : ((r + 1 : ℕ) : K) ≠ 0 := left_ne_zero_of_mul hr
  have hr2 : (r.factorial : K) ≠ 0 := right_ne_zero_of_mul hr
  -- powers of linear forms
  have hpow : ∀ lam : (σ → K) →ₗ[K] K, (∀ w ∈ W, lam w = 0) →
      linForm lam ^ r ∈ certIdeal Φ W r := by
    intro lam hlam
    by_cases h0 : lam = 0
    · subst h0
      have hz : linForm (0 : (σ → K) →ₗ[K] K) = 0 := by simp [linForm]
      cases r with
      | zero =>
        have : certIdeal Φ W 0 = ⊤ := Calculus.obstruction_zero _ _
        rw [this]
        exact Submodule.mem_top
      | succ s =>
        rw [hz, zero_pow (Nat.succ_ne_zero s)]
        exact Ideal.zero_mem _
    · obtain ⟨w, hw⟩ : ∃ w, lam w ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0 (LinearMap.ext hall)
      have hmem : linForm lam ^ (r + 1) ∈ certIdeal Φ W (r + 1) := by
        rw [h]
        refine Ideal.pow_mem_pow ((mem_idealOf W _).mpr fun v hv => ?_) _
        rw [eval_linForm]
        exact hlam v hv
      have hd := dirDeriv_mem_certIdeal hΦ W r w hmem
      have hl : dirDeriv w (linForm lam) = C (lam w) := by
        have hk : ∀ k, dirDeriv w (C (lam (Pi.single k 1)) * X k) =
            C (lam (Pi.single k 1) * w k) := by
          intro k
          rw [Derivation.leibniz, dirDeriv_X, ← algebraMap_eq, Derivation.map_algebraMap,
            smul_zero, add_zero, smul_eq_mul, map_mul]
        have hw' : lam w = ∑ k, lam (Pi.single k 1) * w k := by
          conv_lhs => rw [vec_expand w, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        unfold linForm
        rw [map_sum, hw', map_sum]
        exact Finset.sum_congr rfl fun k _ => hk k
      rw [Derivation.leibniz_pow, hl, Nat.add_sub_cancel] at hd
      have hd' : C ((((r + 1 : ℕ) : K) * lam w)⁻¹) *
          ((r + 1) • linForm lam ^ r • C (lam w)) = linForm lam ^ r := by
        rw [nsmul_eq_mul, smul_eq_mul]
        have hc : ((r + 1 : ℕ) : MvPolynomial σ K) = C ((r + 1 : ℕ) : K) := by simp
        rw [hc]
        have : C ((((r + 1 : ℕ) : K) * lam w)⁻¹) * (C ((r + 1 : ℕ) : K) *
            (linForm lam ^ r * C (lam w))) =
            C ((((r + 1 : ℕ) : K) * lam w)⁻¹ * (((r + 1 : ℕ) : K) * lam w)) *
              linForm lam ^ r := by
          simp only [map_mul]
          ring
        rw [this, inv_mul_cancel₀ (mul_ne_zero hr1 hw), map_one, one_mul]
      rw [← hd']
      exact Ideal.mul_mem_left _ _ hd
  refine le_antisymm (certIdeal_le_pow Φ W r) ?_
  rw [idealOf_pow_gen W r, Ideal.span_le]
  rintro f ⟨hf, hh⟩
  have hprod := component_mem_span_products W r f hf
  rw [homogeneousComponent_eq_self hh] at hprod
  have hle : Submodule.span K (linProducts W r) ≤ (certIdeal Φ W r).restrictScalars K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have hpol := polarization r (MultilinearMap.mkPiAlgebra K (Fin r) (MvPolynomial σ K))
      fun i => linForm (lam i)
    have hL : ∑ e : Equiv.Perm (Fin r), (MultilinearMap.mkPiAlgebra K (Fin r)
        (MvPolynomial σ K)) (fun i => linForm (lam (e i))) =
        (r.factorial : K) • ∏ i, linForm (lam i) := by
      have : ∀ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))),
          (MultilinearMap.mkPiAlgebra K (Fin r) (MvPolynomial σ K))
            (fun i => linForm (lam (e i))) = ∏ i, linForm (lam i) := by
        intro e _
        rw [MultilinearMap.mkPiAlgebra_apply]
        exact Equiv.prod_comp e fun i => linForm (lam i)
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    rw [hL] at hpol
    have hmem : (r.factorial : K) • ∏ i, linForm (lam i) ∈
        (certIdeal Φ W r).restrictScalars K := by
      rw [hpol]
      refine Submodule.sum_mem _ fun s _ => zsmul_mem ?_ _
      rw [MultilinearMap.mkPiAlgebra_apply, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, linForm_sum]
      refine hpow _ fun w hw => ?_
      rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ => hlam i w hw
    have := Submodule.smul_mem _ ((r.factorial : K)⁻¹) hmem
    rwa [smul_smul, inv_mul_cancel₀ hr2, one_smul] at this
  exact hle hprod

end Monotone

section Tau

variable [Infinite K]

theorem saturated_zero (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) :
    certIdeal Φ W 0 = idealOf W ^ 0 := by
  have : certIdeal Φ W 0 = ⊤ := Calculus.obstruction_zero _ _
  rw [this, pow_zero, Ideal.one_eq_top]

/-- `r ≤ τ(W)` iff every order up to `r` is saturated. -/
theorem le_tau_iff (Φ : (σ → K) →ₗ[K] (ι → K)) {W : Submodule K (σ → K)} (hW : W ≠ ⊤)
    (r : ℕ) : r ≤ tau Φ W ↔ ∀ s ≤ r, certIdeal Φ W s = idealOf W ^ s := by
  have hbdd : ∀ q ∈ {r | ∀ s ≤ r, certIdeal Φ W s = idealOf W ^ s}, q ≤ dRel Φ W := by
    intro q hq
    by_contra hlt
    exact certIdeal_ne_of_collision Φ hW (not_le.mp hlt) (hq q (le_refl q))
  constructor
  · intro h s hs
    have hmem := Nat.sSup_mem (s := {r | ∀ s ≤ r, certIdeal Φ W s = idealOf W ^ s})
      ⟨0, fun s hs => by rw [Nat.le_zero.mp hs]; exact saturated_zero Φ W⟩ ⟨_, hbdd⟩
    exact hmem s (hs.trans h)
  · intro h
    exact le_csSup ⟨_, hbdd⟩ h

theorem tau_le_dRel (Φ : (σ → K) →ₗ[K] (ι → K)) {W : Submodule K (σ → K)} (hW : W ≠ ⊤) :
    tau Φ W ≤ dRel Φ W := by
  by_contra h
  exact certIdeal_ne_of_collision Φ hW (not_le.mp h)
    ((le_tau_iff Φ hW _).mp (le_refl _) _ (le_refl _))

/-- `τ = d_rel` iff no nonreduced defect occurs. -/
theorem tau_eq_dRel_iff (Φ : (σ → K) →ₗ[K] (ι → K)) {W : Submodule K (σ → K)} (hW : W ≠ ⊤) :
    tau Φ W = dRel Φ W ↔ ∀ s ≤ dRel Φ W, certIdeal Φ W s = idealOf W ^ s := by
  rw [← le_tau_iff Φ hW]
  exact ⟨fun h => h.ge, fun h => le_antisymm (tau_le_dRel Φ hW) h⟩

/-- In characteristic zero, saturation at one order gives saturation below it. -/
theorem le_tau_iff_defect [CharZero K] {Φ : (σ → K) →ₗ[K] (ι → K)}
    (hΦ : Function.Injective Φ) {W : Submodule K (σ → K)} (hW : W ≠ ⊤) (r : ℕ) :
    r ≤ tau Φ W ↔ codeDefect Φ W r = ⊥ := by
  have hfac : ∀ n : ℕ, (n.factorial : K) ≠ 0 := fun n =>
    Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [le_tau_iff Φ hW, codeDefect_eq Φ W (hfac r), ← certIdeal_eq_pow_iff hΦ]
  refine ⟨fun h => h r (le_refl r), fun h s hs => ?_⟩
  induction hs using Nat.decreasingInduction with
  | self => exact h
  | of_succ k _ ih => exact saturated_of_succ hΦ W (hfac _) ih

/-- **Corollary 3.5.** -/
theorem tau_isGreatest [CharZero K] {Φ : (σ → K) →ₗ[K] (ι → K)}
    (hΦ : Function.Injective Φ) {W : Submodule K (σ → K)} (hW : W ≠ ⊤) :
    IsGreatest {r | r ≤ dRel Φ W ∧ codeDefect Φ W r = ⊥} (tau Φ W) :=
  ⟨⟨tau_le_dRel Φ hW, (le_tau_iff_defect hΦ hW _).mp (le_refl _)⟩,
    fun r hr => (le_tau_iff_defect hΦ hW r).mpr hr.2⟩

theorem tau_eq_dRel_iff_defect [CharZero K] {Φ : (σ → K) →ₗ[K] (ι → K)}
    (hΦ : Function.Injective Φ) {W : Submodule K (σ → K)} (hW : W ≠ ⊤) :
    tau Φ W = dRel Φ W ↔ codeDefect Φ W (dRel Φ W) = ⊥ := by
  rw [← le_tau_iff_defect hΦ hW]
  exact ⟨fun h => h.ge, fun h => le_antisymm (tau_le_dRel Φ hW) h⟩

end Tau

section Sequence

/-- **Theorem 3.2(2), the exact sequence.** For ideals `J ≤ P ≤ N` the inclusions give
`0 → P/J → N/J → N/P → 0`. -/
theorem quotient_exact {R : Type} [CommRing R] {J P N : Ideal R} (hJP : J ≤ P) (hPN : P ≤ N) :
    let a : (P ⧸ J.submoduleOf P) →ₗ[R] (N ⧸ J.submoduleOf N) :=
      Submodule.mapQ _ _ (Submodule.inclusion hPN) fun _ hx => hx
    let b : (N ⧸ J.submoduleOf N) →ₗ[R] (N ⧸ P.submoduleOf N) :=
      Submodule.mapQ _ _ LinearMap.id fun _ hx => hJP hx
    Function.Injective a ∧ Function.Exact a b ∧ Function.Surjective b := by
  intro a b
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
    have h1 : (J.submoduleOf N).mkQ (Submodule.inclusion hPN p) = 0 := hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1 ⊢
    exact h1
  · intro y
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ y
    constructor
    · intro hy
      have h1 : (P.submoduleOf N).mkQ n = 0 := hy
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact ⟨(J.submoduleOf P).mkQ ⟨n.1, h1⟩, rfl⟩
    · rintro ⟨x, hx⟩
      obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← hx]
      show (P.submoduleOf N).mkQ (Submodule.inclusion hPN p) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact p.2
  · intro y
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨(J.submoduleOf N).mkQ n, rfl⟩

end Sequence

end Nightfall.RealCond
