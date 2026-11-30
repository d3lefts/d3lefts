import Mathlib
namespace Nightfall.TensorCharacterV12.RobustGeometry
open Finset
def hd {I : Type*} [Fintype I] [DecidableEq I] (x y : I → Bool) : ℕ :=
  (univ.filter fun i => x i ≠ y i).card
def incidence {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (L : I → Finset K) (j : K) : Finset I :=
  univ.filter fun i => j ∈ L i
noncomputable def rectangle {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K]
    [DecidableEq A] (R : K → Finset A) : Finset (K → A) := by
  classical
  exact univ.filter fun x => ∀ i, x i ∈ R i
def Isolated {K A : Type*} (U : Finset (K → A)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ i : K, (∀ j, j ≠ i → x j = y j) → x = y
end Nightfall.TensorCharacterV12.RobustGeometry

namespace Nightfall.TensorCharacterV12.RobustProduct
open Finset
open Nightfall.TensorCharacterV12.RobustGeometry
noncomputable def indicator {A : Type*} [DecidableEq A] (S : Finset A) : A → ℝ :=
  fun a => if a ∈ S then 1 else 0
noncomputable def positiveSet {A : Type*} [Fintype A] [DecidableEq A] (p : A → ℝ) : Finset A := by
  classical
  exact univ.filter fun a => 0 < p a
noncomputable def modeGap {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (U : Finset (K → A)) (m : K → A) (p : K → A → ℝ) : ℝ := by
  classical
  exact (∑ x ∈ univ \ U, ∏ i, p i (x i)) - ∑ x ∈ U.erase m, ∏ i, p i (x i)
noncomputable def gapLinear {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (U : Finset (K → A)) (m : K → A) (p : K → A → ℝ) (i : K) :
    (A → ℝ) →ₗ[ℝ] ℝ := by
  classical
  exact {
    toFun := fun v =>
      (∑ x ∈ univ \ U, v (x i) * ∏ j ∈ univ.erase i, p j (x j)) -
        ∑ x ∈ U.erase m, v (x i) * ∏ j ∈ univ.erase i, p j (x j)
    map_add' := by
      intro v w
      simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro c v
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,← Finset.mul_sum]
      ring }
end Nightfall.TensorCharacterV12.RobustProduct
