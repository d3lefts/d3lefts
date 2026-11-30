import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV21
open Finset
set_option maxHeartbeats 10000000

def pointBasis {X : Type*} [DecidableEq X] (y : X) : X → ℝ :=
  fun z => if z = y then 1 else 0

noncomputable def rowWeight {X : Type*} [DecidableEq X]
    (A : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (x y : X) : ℝ :=
  A (pointBasis y) x

theorem pointBasis_expansion {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → ℝ) : (∑ y : X, f y • pointBasis y) = f := by
  funext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pointBasis]
  rw [Finset.sum_eq_single z]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem rowWeight_apply {X : Type*} [Fintype X] [DecidableEq X]
    (A : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (f : X → ℝ) (x : X) :
    A f x = ∑ y, rowWeight A x y * f y := by
  calc
    A f x = A (∑ y : X, f y • pointBasis y) x := by rw [pointBasis_expansion]
    _ = _ := by
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rowWeight]
      apply Finset.sum_congr rfl
      intro y _
      ring

theorem rowWeight_zero {X : Type*} [Fintype X] [DecidableEq X]
    (A : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hz : A (fun _ => 1) = 0) (x : X) :
    ∑ y,rowWeight A x y = 0 := by
  have he := rowWeight_apply A (fun _ => 1) x
  rw [hz] at he
  simpa using he.symm

theorem rowWeight_norm {X : Type*} [Fintype X] [DecidableEq X]
    (A : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (a : ℝ)
    (ha : ∀ f : X → ℝ, (∀ y, |f y| ≤ 1) → ∀ x, |A f x| ≤ a)
    (x : X) : ∑ y, |rowWeight A x y| ≤ a := by
  let f : X → ℝ := fun y => if 0 ≤ rowWeight A x y then 1 else -1
  have hf (y : X) : |f y| ≤ 1 := by
    unfold f
    split_ifs <;> norm_num
  have he : A f x = ∑ y, |rowWeight A x y| := by
    rw [rowWeight_apply]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : 0 ≤ rowWeight A x y
    · simp [f,hy,abs_of_nonneg hy]
    · simp [f,hy,abs_of_neg (lt_of_not_ge hy)]
  have hn : 0 ≤ ∑ y, |rowWeight A x y| :=
    Finset.sum_nonneg (fun y _ => abs_nonneg _)
  have h := ha f hf x
  rwa [he,abs_of_nonneg hn] at h

theorem actual_signed_block_bound {X B : Type*} [Fintype X] [DecidableEq X]
    (A : B → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (a : ℝ)
    (hz : ∀ b, A b (fun _ => 1) = 0)
    (ha : ∀ b (f : X → ℝ), (∀ y, |f y| ≤ 1) → ∀ x, |A b f x| ≤ a) :
    (∀ b x f, A b f x = ∑ y, rowWeight (A b) x y * f y) ∧
    (∀ b x, ∑ y,rowWeight (A b) x y = 0) ∧
    (∀ b x, ∑ y, |rowWeight (A b) x y| ≤ a) := by
  exact ⟨fun b x f => rowWeight_apply (A b) f x,
    fun b x => rowWeight_zero (A b) (hz b) x,
    fun b x => rowWeight_norm (A b) a (ha b) x⟩

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.actual_signed_block_bound
