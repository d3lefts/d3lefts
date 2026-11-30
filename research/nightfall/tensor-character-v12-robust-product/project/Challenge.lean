import Geometry
namespace Nightfall.TensorCharacterV12.RobustProduct
open Finset
open Nightfall.TensorCharacterV12.RobustGeometry
set_option maxHeartbeats 15000000
theorem positive_mem {A : Type*} [Fintype A] [DecidableEq A] (v : A → ℝ) (a : A) :
    a ∈ positiveSet v ↔ 0 < v a := by sorry

theorem mode_cone {A : Type*} [Fintype A] [DecidableEq A]
    (m : A) (p : A → ℝ) (F : (A → ℝ) →ₗ[ℝ] ℝ)
    (hp : ∀ a, 0 ≤ p a) (hm : ∀ a, p a ≤ p m)
    (hF : ∀ S : Finset A, m ∈ S → 0 ≤ F (indicator S)) :
    0 ≤ F p := by sorry

theorem indicator_product {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (R : K → Finset A) (x : K → A) :
    (∏ i, indicator (R i) (x i)) = if x ∈ rectangle R then 1 else 0 := by sorry

theorem uniform_mode_gap {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (R : K → Finset A) (U : Finset (K → A)) (m : K → A)
    (hm : ∀ i, m i ∈ R i) (hiso : Isolated U) :
    0 ≤ modeGap U m (fun i => indicator (R i)) := by sorry

theorem mode_gap_update {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (U : Finset (K → A)) (m : K → A) (p : K → A → ℝ) (i : K) (v : A → ℝ) :
    modeGap U m (Function.update p i v) = gapLinear U m p i v := by sorry

theorem product_mode_bound {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (U : Finset (K → A)) (m : K → A) (p : K → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hm : ∀ i a, p i a ≤ p i (m i))
    (hiso : Isolated U) :
    0 ≤ modeGap U m p := by sorry

theorem isolated_product_mass {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (U : Finset (K → A)) (m : K → A) (p : K → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hm : ∀ i a, p i a ≤ p i (m i))
    (hiso : Isolated U) :
    (∑ x ∈ U.erase m, ∏ i, p i (x i)) ≤ ∑ x ∈ univ \ U, ∏ i, p i (x i) := by sorry
end Nightfall.TensorCharacterV12.RobustProduct
