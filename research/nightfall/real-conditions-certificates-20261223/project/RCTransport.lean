import RCMoments
import Mathlib

/-! # Transport along morphisms of configurations (Proposition 6.3) -/

open scoped TensorProduct
open Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

variable {K : Type} [Field K] [DecidableEq K] {σ ι σ' ι' : Type} [Fintype σ]
  [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype σ'] [DecidableEq σ'] [Fintype ι']
  [DecidableEq ι']

theorem powMap_tpow {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (r : ℕ) (T : V →ₗ[K] V') (x : V) : powMap r T (tpow K r x) = tpow K r (T x) :=
  PiTensorProduct.map_tprod (fun _ : Fin r => T) fun _ => x

theorem powMap_moments {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] (r : ℕ) (T : V →ₗ[K] V') {Y : Set V} {Y' : Set V'} (h : ∀ y ∈ Y, T y ∈ Y')
    {t : ⨂[K] _ : Fin r, V} (ht : t ∈ moments r Y) : powMap r T t ∈ moments r Y' := by
  have hle : moments r Y ≤ (moments r Y').comap (powMap r T) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    show powMap r T (tpow K r y) ∈ moments r Y'
    rw [powMap_tpow]
    exact Submodule.subset_span ⟨T y, h y hy, rfl⟩
  exact hle ht

/-- `T^{⊗r}` is injective on the moments of a subspace on which `T` is injective. -/
theorem powMap_injOn {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (r : ℕ) (T : V →ₗ[K] V') (D : Submodule K V) (h : ∀ y ∈ D, T y = 0 → y = 0) :
    ∀ t ∈ moments r (D : Set V), powMap r T t = 0 → t = 0 := by
  have hker : LinearMap.ker (T.comp D.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    exact Subtype.ext (h y.1 y.2 hy)
  obtain ⟨g, hg⟩ := (T.comp D.subtype).exists_leftInverse_of_injective hker
  have hS : ∀ t ∈ moments r (D : Set V), powMap r (D.subtype.comp g) (powMap r T t) = t := by
    intro t ht
    have hle : moments r (D : Set V) ≤ LinearMap.ker
        ((powMap r (D.subtype.comp g)).comp (powMap r T) - LinearMap.id) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
        powMap_tpow, powMap_tpow, sub_eq_zero]
      have : g (T y) = ⟨y, hy⟩ := congrArg (fun f : D →ₗ[K] D => f ⟨y, hy⟩) hg
      show tpow K r (g (T y) : V) = tpow K r y
      rw [this]
    have := hle ht
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
    exact this
  intro t ht h0
  rw [← hS t ht, h0, map_zero]

section Transport

variable {Φ : (σ → K) →ₗ[K] (ι → K)} {W : Submodule K (σ → K)}
  {Φ' : (σ' → K) →ₗ[K] (ι' → K)} {W' : Submodule K (σ' → K)}

/-- Collision points go to collision points. -/
theorem ConfigMorphism.map_localSet (T : ConfigMorphism Φ W Φ' W') (r : ℕ) :
    ∀ y ∈ localSet K (siteVec Φ W) r, T.toMap y ∈ localSet K (siteVec Φ' W') r := by
  intro y hy
  obtain ⟨⟨S, hS⟩, hy⟩ := Set.mem_iUnion.mp hy
  refine Set.mem_iUnion.mpr ⟨⟨S.image T.site, lt_of_le_of_lt Finset.card_image_le hS⟩, ?_⟩
  have hle : localSpan (K := K) (siteVec Φ W) S ≤
      (localSpan (K := K) (siteVec Φ' W') (S.image T.site)).comap T.toMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨c, hc⟩ := T.map_site i
    rw [SetLike.mem_coe, Submodule.mem_comap, hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨T.site i, by exact_mod_cast Finset.mem_image_of_mem _ hi, rfl⟩)
  exact hle hy

theorem redMap_ne_zero (hΦ : Function.Injective Φ) {x : σ → K} (hx : x ∉ W) :
    redMap Φ W x ≠ 0 := by
  intro h
  have : x ∈ LinearMap.ker (redMap Φ W) := h
  rw [ker_redMap hΦ] at this
  exact hx this

theorem ConfigMorphism.target_proper (T : ConfigMorphism Φ W Φ' W') (hΦ : Function.Injective Φ)
    (hW : W ≠ ⊤) : W' ≠ ⊤ := by
  obtain ⟨x, hx, _⟩ := exists_dRel Φ hW
  obtain ⟨x', hx'⟩ := T.map_code _ ⟨x, rfl⟩
  intro h
  have h0 : redMap Φ' W' x' = 0 := by
    show (wordSpace Φ' W').mkQ (Φ' x') = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x', by rw [h]; exact Submodule.mem_top, rfl⟩
  exact redMap_ne_zero hΦ hx (T.injOn _ ⟨x, rfl⟩ (hx'.symm.trans h0))

/-- The relative distance does not increase. -/
theorem ConfigMorphism.dRel_le (T : ConfigMorphism Φ W Φ' W') (hΦ : Function.Injective Φ)
    (hW : W ≠ ⊤) : dRel Φ' W' ≤ dRel Φ W := by
  by_contra hlt
  obtain ⟨x, hx, hw⟩ := exists_dRel Φ hW
  have h1 : redMap Φ W x ∈ localSet K (siteVec Φ W) (dRel Φ W + 1) :=
    (mem_localSet_iff Φ W _ (Φ x)).mpr (mem_editSet_of_weight (by omega))
  have h2 := T.map_localSet _ _ h1
  obtain ⟨x', hx'⟩ := T.map_code _ ⟨x, rfl⟩
  rw [← hx'] at h2
  have h3 : x' ∈ W' := mem_of_mem_editSet (by omega) ((mem_localSet_iff Φ' W' _ (Φ' x')).mp h2)
  have h0 : redMap Φ' W' x' = 0 := by
    show (wordSpace Φ' W').mkQ (Φ' x') = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x', h3, rfl⟩
  exact redMap_ne_zero hΦ hx (T.injOn _ ⟨x, rfl⟩ (hx'.symm.trans h0))

variable [CharZero K]

/-- `Sym^r(T)` maps `O_r` injectively into `O'_r`. -/
theorem ConfigMorphism.map_defect (T : ConfigMorphism Φ W Φ' W') (r : ℕ) :
    ∀ t ∈ codeDefect Φ W r, powMap r T.toMap t ∈ codeDefect Φ' W' r ∧
      (powMap r T.toMap t = 0 → t = 0) := by
  have hr : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  intro t ht
  have h1 := defect_eq_moments (siteVec Φ W) (codeQuot Φ W) hr
  have h2 := defect_eq_moments (siteVec Φ' W') (codeQuot Φ' W') hr
  have ht' : t ∈ defect (siteVec Φ W) (codeQuot Φ W) r := ht
  rw [h1] at ht'
  constructor
  · show _ ∈ defect (siteVec Φ' W') (codeQuot Φ' W') r
    rw [h2]
    exact ⟨powMap_moments r _ T.map_code ht'.1, powMap_moments r _ (T.map_localSet r) ht'.2⟩
  · exact powMap_injOn r T.toMap _ T.injOn t ht'.1

theorem finrank_le_of_injOn {F E E' : Type} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup E'] [Module F E'] [Module.Finite F E'] (f : E →ₗ[F] E') (P : Submodule F E) (P' : Submodule F E')
    (h : ∀ t ∈ P, f t ∈ P' ∧ (f t = 0 → t = 0)) :
    Module.finrank F P ≤ Module.finrank F P' := by
  let g : P →ₗ[F] P' := f.restrict fun t ht => (h t ht).1
  refine LinearMap.finrank_le_finrank_of_injective (f := g) ?_
  rw [injective_iff_map_eq_zero]
  intro t ht
  exact Subtype.ext ((h t.1 t.2).2 (congrArg Subtype.val ht))

theorem ConfigMorphism.finrank_defect_le (T : ConfigMorphism Φ W Φ' W') (r : ℕ) :
    Module.finrank K (codeDefect Φ W r) ≤ Module.finrank K (codeDefect Φ' W' r) :=
  @finrank_le_of_injOn K (⨂[K] _ : Fin r, QuotSpace Φ W) (⨂[K] _ : Fin r, QuotSpace Φ' W')
    _ _ _ _ _ inferInstance (powMap r T.toMap) (codeDefect Φ W r) (codeDefect Φ' W' r)
    (T.map_defect r)

/-- The certificate threshold does not increase. -/
theorem ConfigMorphism.tau_le (T : ConfigMorphism Φ W Φ' W') (hΦ : Function.Injective Φ)
    (hΦ' : Function.Injective Φ') (hW : W ≠ ⊤) : tau Φ' W' ≤ tau Φ W := by
  have : Infinite K := CharZero.infinite K
  have hW' := T.target_proper hΦ hW
  have h := (le_tau_iff_defect hΦ' hW' _).mp (le_refl (tau Φ' W'))
  rw [le_tau_iff_defect hΦ hW, Submodule.eq_bot_iff]
  intro t ht
  obtain ⟨h1, h2⟩ := T.map_defect _ t ht
  rw [h, Submodule.mem_bot] at h1
  exact h2 h1

end Transport

/-- A linear map pushes the moment of a law on `Y` to the moment of a law on `Y'`. -/
theorem isLawMoment_map {V V' : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (r : ℕ) (T : V →ₗ[ℝ] V') {Y : Set V} {Y' : Set V'} (h : ∀ y ∈ Y, T y ∈ Y')
    {t : ⨂[ℝ] _ : Fin r, V} (ht : IsLawMoment r Y t) : IsLawMoment r Y' (powMap r T t) := by
  obtain ⟨κ, hκ, p, y, hp, h1, hy, rfl⟩ := ht
  refine ⟨κ, hκ, p, fun l => T (y l), hp, h1, fun l => h _ (hy l), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, powMap_tpow]

end Nightfall.RealCond
