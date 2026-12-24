import RCMoments
import Nightfall.RCPP.Realization
import Mathlib

/-! # Two supplements: the point-mass form of 4.3(c) and the dimension formula of 6.2 -/

open scoped TensorProduct
open Nightfall.Composition

set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

/-- `x₁ ⊗ … ⊗ x_r ↦ ∏ f(x_i)`. -/
noncomputable def powFunctional {V : Type} [AddCommGroup V] [Module ℝ V] (r : ℕ) (f : V →ₗ[ℝ] ℝ) :
    (⨂[ℝ] _ : Fin r, V) →ₗ[ℝ] ℝ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compLinearMap fun _ => f)

theorem powFunctional_tpow {V : Type} [AddCommGroup V] [Module ℝ V] (r : ℕ) (f : V →ₗ[ℝ] ℝ)
    (x : V) : powFunctional r f (tpow ℝ r x) = f x ^ r := by
  unfold powFunctional tpow
  rw [PiTensorProduct.lift.tprod]
  simp

/-- A law on `D` and a law on `Z` with `D ∩ Z ⊆ {0}` and the same second moment are both
concentrated at `0`. -/
theorem second_moment_point_mass {V : Type} [AddCommGroup V] [Module ℝ V] (D : Submodule ℝ V)
    (Z : Set V) (hDZ : ∀ y ∈ D, y ∈ Z → y = 0) {κ κ' : Type} [Fintype κ] [Fintype κ']
    (p : κ → ℝ) (x : κ → V) (q : κ' → ℝ) (z : κ' → V) (hp : ∀ j, 0 ≤ p j) (hx : ∀ j, x j ∈ D)
    (hq : ∀ l, 0 ≤ q l) (hz : ∀ l, z l ∈ Z)
    (h : ∑ j, p j • tpow ℝ 2 (x j) = ∑ l, q l • tpow ℝ 2 (z l)) :
    (∀ j, 0 < p j → x j = 0) ∧ ∀ l, 0 < q l → z l = 0 := by
  have hmom : ∀ f : Module.Dual ℝ V,
      ∑ j, p j * f (x j) ^ (2 * 1) = ∑ l, q l * f (z l) ^ (2 * 1) := by
    intro f
    have h1 := congrArg (powFunctional 2 f) h
    rw [map_sum, map_sum] at h1
    simpa only [map_smul, smul_eq_mul, powFunctional_tpow, Nat.mul_one] using h1
  have h2 : ∀ l, 0 < q l → z l = 0 := fun l hl =>
    hDZ _ (RCPP.even_moment_support Finset.univ Finset.univ x z p q (fun l _ => hq l) D
      (fun j _ => hx j) one_pos hmom l (Finset.mem_univ l) hl) (hz l)
  refine ⟨fun j hj => ?_, h2⟩
  refine (Module.forall_dual_apply_eq_zero_iff ℝ (x j)).mp fun f => ?_
  have h3 : ∑ l, q l * f (z l) ^ (2 * 1) = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases (hq l).lt_or_eq with hl | hl
    · rw [h2 l hl, map_zero]
      simp
    · rw [← hl, zero_mul]
  have h4 := hmom f
  rw [h3] at h4
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hp j) (by rw [Nat.mul_one]; exact sq_nonneg _)).mp h4 j (Finset.mem_univ j)
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact absurd h6 hj.ne'
  · exact pow_eq_zero_iff (by norm_num) |>.mp h6

theorem codeQuot_inter_zero {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (Φ : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (W : Submodule ℝ (σ → ℝ)) {r : ℕ} (hr : 1 ≤ r)
    (hd : r ≤ dRel Φ W) :
    ∀ y ∈ codeQuot Φ W, y ∈ localSet ℝ (siteVec Φ W) r → y = 0 := by
  classical
  intro y h1 h2
  have h : y ∈ (codeQuot Φ W : Set (QuotSpace Φ W)) ∩ localSet ℝ (siteVec Φ W) r := ⟨h1, h2⟩
  rw [codeQuot_inter_localSet Φ W hr hd] at h
  exact h

/-- **6.2, dimension formula.** -/
theorem obstruction_finrank {K X V : Type} [Field K] [AddCommGroup V] [Module K V] (φ : X → V)
    {A B : Set X} (hA : A.Finite) (hB : B.Finite) :
    Module.finrank K (↥(RCPP.Lin (K := K) φ A ⊓ RCPP.Lin φ B) ⧸
        (RCPP.Lin (K := K) φ (A ∩ B)).comap (RCPP.Lin (K := K) φ A ⊓ RCPP.Lin φ B).subtype) +
      Module.finrank K (RCPP.Lin (K := K) φ (A ∪ B)) +
      Module.finrank K (RCPP.Lin (K := K) φ (A ∩ B)) =
    Module.finrank K (RCPP.Lin (K := K) φ A) + Module.finrank K (RCPP.Lin (K := K) φ B) := by
  have fA : FiniteDimensional K (RCPP.Lin (K := K) φ A) :=
    FiniteDimensional.span_of_finite K (hA.image φ)
  have fB : FiniteDimensional K (RCPP.Lin (K := K) φ B) :=
    FiniteDimensional.span_of_finite K (hB.image φ)
  have hle : RCPP.Lin (K := K) φ (A ∩ B) ≤ RCPP.Lin (K := K) φ A ⊓ RCPP.Lin φ B :=
    le_inf (Submodule.span_mono (Set.image_mono Set.inter_subset_left))
      (Submodule.span_mono (Set.image_mono Set.inter_subset_right))
  have hsup : RCPP.Lin (K := K) φ (A ∪ B) = RCPP.Lin (K := K) φ A ⊔ RCPP.Lin φ B := by
    unfold RCPP.Lin
    rw [Set.image_union, Submodule.span_union]
  have h1 := Submodule.finrank_quotient_add_finrank
    ((RCPP.Lin (K := K) φ (A ∩ B)).submoduleOf (RCPP.Lin (K := K) φ A ⊓ RCPP.Lin φ B))
  rw [(Submodule.submoduleOfEquivOfLe hle).finrank_eq] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (RCPP.Lin (K := K) φ A)
    (RCPP.Lin (K := K) φ B)
  rw [hsup]
  unfold Submodule.submoduleOf at h1
  omega

end Nightfall.RealCond
