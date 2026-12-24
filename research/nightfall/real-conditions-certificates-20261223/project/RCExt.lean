import RCThreshold

/-! # Extension of scalars (Lemma 2.4) -/

open Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

variable {F K : Type} [Field F] [Field K] [Algebra F K] {σ ι : Type} [Fintype σ]
  [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- A vector over `F`, read over `K`. -/
def baseVec (F K : Type) [Field F] [Field K] [Algebra F K] {τ : Type} (x : τ → F) : τ → K :=
  fun k => algebraMap F K (x k)

/-- `Φ ⊗ K`: the same generator matrix over `K`. -/
def extCode (K : Type) [Field K] [Algebra F K] (Φ : (σ → F) →ₗ[F] (ι → F)) :
    (σ → K) →ₗ[K] (ι → K) where
  toFun a i := ∑ k, a k * algebraMap F K (Φ (Pi.single k 1) i)
  map_add' a b := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- `W ⊗ K`. -/
def extSpace (K : Type) [Field K] [Algebra F K] (W : Submodule F (σ → F)) :
    Submodule K (σ → K) :=
  Submodule.span K (baseVec F K '' (W : Set (σ → F)))

theorem extCode_baseVec (Φ : (σ → F) →ₗ[F] (ι → F)) (x : σ → F) :
    extCode K Φ (baseVec F K x) = baseVec F K (Φ x) := by
  funext i
  have h : Φ x i = ∑ k, x k * Φ (Pi.single k 1) i := by
    conv_lhs => rw [vec_expand x, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  show ∑ k, algebraMap F K (x k) * algebraMap F K (Φ (Pi.single k 1) i) = algebraMap F K (Φ x i)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun k _ => (map_mul _ _ _).symm

/-- An `F`-linear functional of `K`, applied to every coordinate. -/
def slice {τ : Type} (l : K →ₗ[F] F) (y : τ → K) : τ → F := fun k => l (y k)

theorem slice_extCode (Φ : (σ → F) →ₗ[F] (ι → F)) (l : K →ₗ[F] F) (y : σ → K) :
    slice l (extCode K Φ y) = Φ (slice l y) := by
  funext i
  have h : Φ (slice l y) i = ∑ k, slice l y k * Φ (Pi.single k 1) i := by
    conv_lhs => rw [vec_expand (slice l y), map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [h]
  show l (∑ k, y k * algebraMap F K (Φ (Pi.single k 1) i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- Membership in `W ⊗ K` is decided by the slices. -/
theorem mem_extSpace_iff (W : Submodule F (σ → F)) (y : σ → K) :
    y ∈ extSpace K W ↔ ∀ l : K →ₗ[F] F, slice l y ∈ W := by
  classical
  constructor
  · intro hy
    unfold extSpace at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      intro l
      have : slice l (baseVec F K w) = l 1 • w := by
        funext k
        show l (algebraMap F K (w k)) = l 1 * w k
        rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
      rw [this]
      exact W.smul_mem _ hw
    | zero =>
      intro l
      have : slice l (0 : σ → K) = 0 := funext fun k => map_zero l
      rw [this]
      exact W.zero_mem
    | add a b _ _ ha hb =>
      intro l
      have : slice l (a + b) = slice l a + slice l b := funext fun k => map_add l _ _
      rw [this]
      exact W.add_mem (ha l) (hb l)
    | smul c a _ ha =>
      intro l
      exact ha (l.comp (LinearMap.mulLeft F c))
  · intro h
    let b := Module.Basis.ofVectorSpace F K
    let s := Finset.univ.biUnion fun k => (b.repr (y k)).support
    have hy : y = ∑ j ∈ s, b j • baseVec F K (slice (b.coord j) y) := by
      funext k
      rw [Finset.sum_apply]
      have h1 : y k = ∑ j ∈ s, b.repr (y k) j • b j := by
        conv_lhs => rw [← b.linearCombination_repr (y k)]
        rw [Finsupp.linearCombination_apply]
        exact Finsupp.sum_of_support_subset _
          (Finset.subset_biUnion_of_mem (fun k => (b.repr (y k)).support) (Finset.mem_univ k)) _
          fun j _ => zero_smul F _
      conv_lhs => rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, Algebra.smul_def]
      rfl
    rw [hy]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, h (b.coord j), rfl⟩)

theorem exists_unit_functional (F K : Type) [Field F] [Field K] [Algebra F K] :
    ∃ l : K →ₗ[F] F, ∀ x : F, l (algebraMap F K x) = x := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F K).injective)
  exact ⟨l, fun x => congrArg (fun T : F →ₗ[F] F => T x) hl⟩

theorem baseVec_mem_iff (W : Submodule F (σ → F)) (x : σ → F) :
    baseVec F K x ∈ extSpace K W ↔ x ∈ W := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := exists_unit_functional F K
    have h1 := (mem_extSpace_iff W _).mp h l
    have h2 : slice l (baseVec F K x) = x := funext fun k => hl (x k)
    rwa [h2] at h1
  · exact fun h => Submodule.subset_span ⟨x, h, rfl⟩

theorem extSpace_ne_top {W : Submodule F (σ → F)} (hW : W ≠ ⊤) : extSpace K W ≠ ⊤ := by
  intro h
  apply hW
  rw [Submodule.eq_top_iff']
  intro x
  rw [← baseVec_mem_iff (K := K) W, h]
  exact Submodule.mem_top

theorem extCode_injective {Φ : (σ → F) →ₗ[F] (ι → F)} (hΦ : Function.Injective Φ) :
    Function.Injective (extCode K Φ) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h : y ∈ extSpace K (⊥ : Submodule F (σ → F)) := by
    rw [mem_extSpace_iff]
    intro l
    rw [Submodule.mem_bot]
    apply hΦ
    rw [← slice_extCode, hy, map_zero]
    exact funext fun _ => map_zero l
  unfold extSpace at h
  have hb : baseVec F K '' ((⊥ : Submodule F (σ → F)) : Set (σ → F)) ⊆ {0} := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx
    exact funext fun _ => map_zero _
  exact (Submodule.span_eq_bot.mpr fun x hx => hb hx).le h

/-- **Lemma 2.4 (extension of scalars).** -/
theorem dRel_ext (Φ : (σ → F) →ₗ[F] (ι → F)) (W : Submodule F (σ → F)) :
    dRel (extCode K Φ) (extSpace K W) = dRel Φ W := by
  classical
  by_cases hW : W = ⊤
  · have h1 : extSpace K W = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      rw [mem_extSpace_iff, hW]
      exact fun _ => Submodule.mem_top
    unfold dRel
    rw [h1, hW]
    simp
  · apply le_antisymm
    · obtain ⟨x, hx, hw⟩ := exists_dRel Φ hW
      have h1 := dRel_le (Φ := extCode K Φ) (W := extSpace K W) (x := baseVec F K x)
        fun h => hx ((baseVec_mem_iff W x).mp h)
      rw [extCode_baseVec] at h1
      refine h1.trans (le_of_le_of_eq ?_ hw)
      rw [weight_le_iff]
      obtain ⟨S, hS, hz⟩ := weight_le_iff.mp (le_refl (weight (Φ x)))
      refine ⟨S, hS, fun i hi => ?_⟩
      show algebraMap F K (Φ x i) = 0
      rw [hz i hi, map_zero]
    · obtain ⟨y, hy, hw⟩ := exists_dRel (extCode K Φ) (extSpace_ne_top (K := K) hW)
      rw [mem_extSpace_iff] at hy
      push Not at hy
      obtain ⟨l, hl⟩ := hy
      refine (dRel_le (Φ := Φ) hl).trans (le_of_le_of_eq ?_ hw)
      rw [weight_le_iff]
      obtain ⟨S, hS, hz⟩ := weight_le_iff.mp (le_refl (weight (extCode K Φ y)))
      refine ⟨S, hS, fun i hi => ?_⟩
      rw [← slice_extCode]
      show l (extCode K Φ y i) = 0
      rw [hz i hi, map_zero]

end Nightfall.RealCond
