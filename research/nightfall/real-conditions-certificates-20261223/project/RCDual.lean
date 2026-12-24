import RCForms
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Duality between the nonreduced defect and the common moments

The pairing `f, ∑ a_j [Φ x_j]^{⊗r} ↦ ∑ a_j f(x_j)` identifies the degree-`r` part of
`I(W)^r / J_r(W)` with the dual of the space of common moments, over any infinite field and at
every order. -/

open scoped TensorProduct
open MvPolynomial Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

section Generic

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]

theorem eq_zero_of_dual (t : E) (h : ∀ g : Module.Dual K E, g t = 0) : t = 0 :=
  (Module.forall_dual_apply_eq_zero_iff K t).mp h

theorem split_functional (A B : Submodule K E) (g : Module.Dual K E)
    (h : ∀ t ∈ A ⊓ B, g t = 0) : ∃ g₁ g₂ : Module.Dual K E, g = g₁ + g₂ ∧
      (∀ t ∈ A, g₁ t = 0) ∧ ∀ t ∈ B, g₂ t = 0 := by
  have hann : g ∈ (A ⊓ B).dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr h
  rw [Subspace.dualAnnihilator_inf_eq] at hann
  obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := Submodule.mem_sup.mp hann
  exact ⟨g₁, g₂, rfl, (Submodule.mem_dualAnnihilator _).mp h₁,
    (Submodule.mem_dualAnnihilator _).mp h₂⟩

theorem restrict_surjective (A : Submodule K E) (d : Module.Dual K A) :
    ∃ g : Module.Dual K E, ∀ t : A, g t.1 = d t := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend d
  exact ⟨g, fun t => congrArg (fun f : A →ₗ[K] K => f t) hg⟩

end Generic

variable {K : Type} [Field K] [DecidableEq K] [Infinite K] {σ ι : Type} [Fintype σ]
  [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- The common `r`-th moments of signed laws on `D` and on `Z'_r`. -/
noncomputable def commonMoments (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) (r : ℕ) :
    Submodule K (⨂[K] _ : Fin r, QuotSpace Φ W) :=
  moments r (codeQuot Φ W : Set (QuotSpace Φ W)) ⊓ moments r (localSet K (siteVec Φ W) r)

theorem codeDefect_eq (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) {r : ℕ}
    (hr : (r.factorial : K) ≠ 0) : codeDefect Φ W r = commonMoments Φ W r :=
  defect_eq_moments _ _ hr

/-- A functional vanishing on `Z'_r` gives a certificate. -/
theorem formOf_mem_certIdeal (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) (r : ℕ)
    (g : Module.Dual K (⨂[K] _ : Fin r, QuotSpace Φ W))
    (hg : ∀ t ∈ moments r (localSet K (siteVec Φ W) r), g t = 0) :
    formOf r (redMap Φ W) g ∈ certIdeal Φ W r := by
  rw [certIdeal_eq]
  have h : formOf r (redMap Φ W) g =
      aeval (coordForm Φ) (formOf r (wordSpace Φ W).mkQ g) := by
    apply MvPolynomial.funext
    intro a
    rw [eval_aeval_coordForm, eval_formOf, eval_formOf]
    rfl
  rw [h]
  refine Ideal.mem_map_of_mem _ ((Recoverability.mem_vanishingIdeal _ _).mpr fun z hz => ?_)
  rw [eval_formOf]
  exact hg _ (Submodule.subset_span ⟨_, (mem_localSet_iff Φ W r z).mpr hz, rfl⟩)

/-- A degree-`r` certificate comes from a form of degree `r` on words that vanishes on `Z_r`. -/
theorem exists_word_form {Φ : (σ → K) →ₗ[K] (ι → K)} (hΦ : Function.Injective Φ)
    (W : Submodule K (σ → K)) (r : ℕ) {f : MvPolynomial σ K} (hf : f ∈ certIdeal Φ W r)
    (hh : f.IsHomogeneous r) :
    ∃ G : MvPolynomial ι K, G.IsHomogeneous r ∧ f = aeval (coordForm Φ) G ∧
      G ∈ Recoverability.vanishingIdeal (editSet (wordSpace Φ W) r) := by
  rw [certIdeal_eq] at hf
  obtain ⟨G, hG, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (aeval_coordForm_surjective hΦ)).mp hf
  refine ⟨homogeneousComponent r G, homogeneousComponent_isHomogeneous r G, ?_, ?_⟩
  · have h := RCPP.homogeneousComponent_aeval_linear (coordForm Φ) (coordForm_homogeneous Φ) G r
    rw [← h]
    exact (homogeneousComponent_eq_self hh).symm
  · rw [← editChain_eq] at hG ⊢
    have hcone : RCPP.IsCone (wordSpace Φ W : Set (ι → K)) := fun y hy t =>
      (wordSpace Φ W).smul_mem t hy
    exact RCPP.homClosed_vanishingIdeal (RCPP.isCone_editChain hcone r) G hG r

/-- The identity code sends the words' ideal to itself. -/
theorem word_form_mem_pow (U : Submodule K (ι → K)) (r : ℕ) {G : MvPolynomial ι K}
    (hG : G ∈ Recoverability.vanishingIdeal (editSet U r)) : G ∈ idealOf U ^ r := by
  have h := certIdeal_le_pow (LinearMap.id : (ι → K) →ₗ[K] (ι → K)) U r
  apply h
  rw [certIdeal_eq]
  have hU : wordSpace (LinearMap.id : (ι → K) →ₗ[K] (ι → K)) U = U := Submodule.map_id U
  rw [hU]
  have hid : aeval (coordForm (LinearMap.id : (ι → K) →ₗ[K] (ι → K))) G = G := by
    apply MvPolynomial.funext
    intro a
    rw [eval_aeval_coordForm]
    rfl
  have := Ideal.mem_map_of_mem (aeval (coordForm (LinearMap.id : (ι → K) →ₗ[K] (ι → K)))) hG
  rwa [hid] at this

/-- **The pairing decides certificates.** The form of a functional `g` is a certificate iff `g`
vanishes on the common moments. -/
theorem formOf_mem_iff {Φ : (σ → K) →ₗ[K] (ι → K)} (hΦ : Function.Injective Φ)
    (W : Submodule K (σ → K)) (r : ℕ) (g : Module.Dual K (⨂[K] _ : Fin r, QuotSpace Φ W)) :
    formOf r (redMap Φ W) g ∈ certIdeal Φ W r ↔ ∀ t ∈ commonMoments Φ W r, g t = 0 := by
  constructor
  · intro hf
    obtain ⟨G, hGh, hfG, hGv⟩ := exists_word_form hΦ W r hf (formOf_homogeneous _ _ _)
    have hGp := word_form_mem_pow _ r hGv
    have hker : LinearMap.ker (wordSpace Φ W).mkQ = wordSpace Φ W := Submodule.ker_mkQ _
    rw [← hker] at hGp
    obtain ⟨g', hg'⟩ := exists_formOf _ r hGp hGh
    have h2 : ∀ t ∈ moments r (localSet K (siteVec Φ W) r), g' t = 0 := by
      intro t ht
      have hle : moments r (localSet K (siteVec Φ W) r) ≤ LinearMap.ker g' := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z, rfl⟩ := (wordSpace Φ W).mkQ_surjective y
        rw [SetLike.mem_coe, LinearMap.mem_ker, ← eval_formOf, hg']
        exact (Recoverability.mem_vanishingIdeal _ _).mp hGv z ((mem_localSet_iff Φ W r z).mp hy)
      exact hle ht
    have h1 : formOf r (redMap Φ W) (g - g') = 0 := by
      apply MvPolynomial.funext
      intro a
      have e1 : eval a (formOf r (redMap Φ W) g) = eval (Φ a) G := by
        rw [hfG, eval_aeval_coordForm]
      have e2 : eval (Φ a) G = g' (tpow K r (redMap Φ W a)) := by
        rw [← hg', eval_formOf]
        rfl
      rw [eval_formOf, LinearMap.sub_apply, ← eval_formOf, e1, e2, sub_self, map_zero]
    rintro t ⟨htD, htZ⟩
    have h3 := (formOf_eq_zero_iff r (redMap Φ W) (g - g')).mp h1 t htD
    rw [LinearMap.sub_apply, h2 t htZ, sub_zero] at h3
    exact h3
  · intro hg
    obtain ⟨g₁, g₂, rfl, h₁, h₂⟩ := @split_functional K _ (⨂[K] _ : Fin r, QuotSpace Φ W) _ _
      (moments r (codeQuot Φ W : Set (QuotSpace Φ W)))
      (moments r (localSet K (siteVec Φ W) r)) g hg
    have hz : formOf r (redMap Φ W) g₁ = 0 :=
      (formOf_eq_zero_iff r _ g₁).mpr h₁
    have hadd : formOf r (redMap Φ W) (g₁ + g₂) =
        formOf r (redMap Φ W) g₁ + formOf r (redMap Φ W) g₂ :=
      map_add (formMap r (redMap Φ W)) g₁ g₂
    rw [hadd, hz, zero_add]
    exact formOf_mem_certIdeal Φ W r g₂ h₂

/-- **Saturation criterion.** `J_r(W) = I(W)^r` iff `D` and `Z'_r` have no nonzero common
`r`-th moment. -/
theorem certIdeal_eq_pow_iff {Φ : (σ → K) →ₗ[K] (ι → K)} (hΦ : Function.Injective Φ)
    (W : Submodule K (σ → K)) (r : ℕ) :
    certIdeal Φ W r = idealOf W ^ r ↔ commonMoments Φ W r = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro t ht
    refine @eq_zero_of_dual K _ (⨂[K] _ : Fin r, QuotSpace Φ W) _ _ t fun g => ?_
    refine (formOf_mem_iff hΦ W r g).mp ?_ t ht
    rw [h]
    have := formOf_mem (redMap Φ W) r g
    rwa [ker_redMap hΦ W] at this
  · intro h
    refine le_antisymm (certIdeal_le_pow Φ W r) ?_
    rw [idealOf_pow_gen W r, Ideal.span_le]
    rintro f ⟨hf, hh⟩
    rw [← ker_redMap hΦ W] at hf
    obtain ⟨g, rfl⟩ := exists_formOf _ r hf hh
    refine (formOf_mem_iff hΦ W r g).mpr fun t ht => ?_
    rw [h, Submodule.mem_bot] at ht
    rw [ht, map_zero]

/-- **Dual form of the nonreduced defect.** There is a surjective linear map from the degree-`r`
part of `I(W)^r` to the dual of the common moments whose kernel is the degree-`r` part of
`J_r(W)`; it sends `f` to `∑ a_j [Φ x_j]^{⊗r} ↦ ∑ a_j f(x_j)`. -/
theorem defect_pairing {Φ : (σ → K) →ₗ[K] (ι → K)} (hΦ : Function.Injective Φ)
    (W : Submodule K (σ → K)) (r : ℕ) :
    ∃ P : RCPP.topPart (idealOf W ^ r) r →ₗ[K] Module.Dual K (commonMoments Φ W r),
      Function.Surjective P ∧
      (∀ f, P f = 0 ↔ (f : MvPolynomial σ K) ∈ RCPP.topPart (certIdeal Φ W r) r) ∧
      ∀ (f : RCPP.topPart (idealOf W ^ r) r) (n : ℕ) (a : Fin n → K) (x : Fin n → σ → K)
        (ht : ∑ j, a j • tpow K r (redMap Φ W (x j)) ∈ commonMoments Φ W r),
        P f ⟨_, ht⟩ = ∑ j, a j * eval (x j) (f : MvPolynomial σ K) := by
  have hmem : ∀ g, formMap r (redMap Φ W) g ∈ RCPP.topPart (idealOf W ^ r) r := by
    intro g
    refine ⟨?_, formOf_homogeneous r _ g⟩
    have := formOf_mem (redMap Φ W) r g
    rwa [ker_redMap hΦ W] at this
  let A : Module.Dual K (⨂[K] _ : Fin r, QuotSpace Φ W) →ₗ[K]
      RCPP.topPart (idealOf W ^ r) r := (formMap r (redMap Φ W)).codRestrict _ hmem
  have hA : Function.Surjective A := by
    rintro ⟨f, hf, hh⟩
    have hf' : f ∈ idealOf (LinearMap.ker (redMap Φ W)) ^ r := by
      rw [ker_redMap hΦ W]
      exact hf
    obtain ⟨g, hg⟩ := exists_formOf _ r hf' hh
    exact ⟨g, Subtype.ext hg⟩
  let R : Module.Dual K (⨂[K] _ : Fin r, QuotSpace Φ W) →ₗ[K]
      Module.Dual K (commonMoments Φ W r) := (commonMoments Φ W r).dualRestrict
  have hR : Function.Surjective R := by
    intro d
    obtain ⟨g, hg⟩ := @restrict_surjective K _ (⨂[K] _ : Fin r, QuotSpace Φ W) _ _
      (commonMoments Φ W r) d
    exact ⟨g, LinearMap.ext hg⟩
  have hker : LinearMap.ker A ≤ LinearMap.ker R := by
    intro g hg
    have h0 : formOf r (redMap Φ W) g = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hg)
    rw [LinearMap.mem_ker]
    ext t
    refine (formOf_mem_iff hΦ W r g).mp ?_ t.1 t.2
    rw [h0]
    exact Ideal.zero_mem _
  let P := ((LinearMap.ker A).liftQ R hker).comp
    (A.quotKerEquivOfSurjective hA).symm.toLinearMap
  have hP : ∀ g, P (A g) = R g := by
    intro g
    have h1 : (A.quotKerEquivOfSurjective hA).symm (A g) = (LinearMap.ker A).mkQ g := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    show (LinearMap.ker A).liftQ R hker ((A.quotKerEquivOfSurjective hA).symm (A g)) = R g
    rw [h1]
    rfl
  refine ⟨P, ?_, ?_, ?_⟩
  · intro d
    obtain ⟨g, hg⟩ := hR d
    exact ⟨A g, by rw [hP, hg]⟩
  · intro f
    obtain ⟨g, rfl⟩ := hA f
    rw [hP]
    constructor
    · intro h
      refine ⟨(formOf_mem_iff hΦ W r g).mpr fun t ht => ?_, formOf_homogeneous r _ g⟩
      exact congrArg (fun d : Module.Dual K (commonMoments Φ W r) => d ⟨t, ht⟩) h
    · intro h
      ext t
      exact (formOf_mem_iff hΦ W r g).mp h.1 t.1 t.2
  · intro f n a x ht
    obtain ⟨g, rfl⟩ := hA f
    rw [hP]
    show g (∑ j, a j • tpow K r (redMap Φ W (x j))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    exact (eval_formOf r (redMap Φ W) g (x j)).symm

end Nightfall.RealCond
