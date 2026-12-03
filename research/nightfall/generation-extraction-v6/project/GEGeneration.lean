import Mathlib

/-! Section 12.2. Finite relation dual certificate: weak duality in nats
and the matching reciprocal witness. The optimization/attainment and
mutual-information representation are separate endpoints. -/
namespace Nightfall.GEv6
open Finset Real
section
variable {X Z : Type*} [Fintype X] [Fintype Z]

noncomputable def neighborhoodMass (N : X → Z → Prop) [DecidableRel N]
    (q : Z → ℝ) (x : X) : ℝ := ∑ z, if N x z then q z else 0

theorem relation_mass_bound (N : X → Z → Prop) [DecidableRel N]
    (p y : X → ℝ) (q : Z → ℝ) (hq : ∀ z, 0 ≤ q z)
    (hq1 : ∑ z, q z = 1)
    (hd : ∀ z, (∑ x, if N x z then p x*y x else 0) ≤ 1) :
    (∑ x, p x*y x*neighborhoodMass N q x) ≤ 1 := by
  unfold neighborhoodMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ z, ∑ x, p x*y x*(if N x z then q z else 0)) =
        ∑ z, q z * (∑ x, if N x z then p x*y x else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      split <;> simp_all <;> ring
    _ ≤ ∑ z, q z * 1 := Finset.sum_le_sum (fun z _ =>
      mul_le_mul_of_nonneg_left (hd z) (hq z))
    _ = 1 := by simpa using hq1

theorem log_weak_duality (p a y : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (ha : ∀ x, 0 < a x)
    (hy : ∀ x, 0 < y x) (hbudget : (∑ x, p x*y x*a x) ≤ 1) :
    (∑ x, p x*Real.log (y x)) ≤ ∑ x, p x*Real.log (1/a x) := by
  have h : (∑ x, p x * (Real.log (y x) + Real.log (a x))) ≤
      ∑ x, p x*(y x*a x-1) := by
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hp x)
    rw [← Real.log_mul (hy x).ne' (ha x).ne']
    exact Real.log_le_sub_one_of_pos (mul_pos (hy x) (ha x))
  simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← mul_assoc, hp1] at h
  have hr : (∑ x, p x*Real.log (1/a x)) =
      -(∑ x, p x*Real.log (a x)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [one_div, Real.log_inv, mul_neg]
  rw [hr]
  linarith

theorem relation_weak_duality (N : X → Z → Prop) [DecidableRel N]
    (p y : X → ℝ) (q : Z → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1)
    (ha : ∀ x, 0 < neighborhoodMass N q x) (hy : ∀ x, 0 < y x)
    (hd : ∀ z, (∑ x, if N x z then p x*y x else 0) ≤ 1) :
    (∑ x, p x*Real.log (y x)) ≤
      ∑ x, p x*Real.log (1/neighborhoodMass N q x) :=
  log_weak_duality p (neighborhoodMass N q) y hp hp1 ha hy
    (relation_mass_bound N p y q hq hq1 hd)

/-- A matching reciprocal dual certifies global optimality among all finite
center-law objectives with positive neighborhood masses. -/
theorem matching_center_optimal (N : X → Z → Prop) [DecidableRel N]
    (p : X → ℝ) (q₀ : Z → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (ha₀ : ∀ x, 0 < neighborhoodMass N q₀ x)
    (hd : ∀ z, (∑ x, if N x z then p x*(1/neighborhoodMass N q₀ x) else 0) ≤ 1) :
    ∀ q : Z → ℝ, (∀ z, 0 ≤ q z) → (∑ z, q z = 1) →
      (∀ x, 0 < neighborhoodMass N q x) →
      (∑ x, p x*Real.log (1/neighborhoodMass N q₀ x)) ≤
      ∑ x, p x*Real.log (1/neighborhoodMass N q x) := by
  intro q hq hq1 ha
  exact relation_weak_duality N p (fun x => 1/neighborhoodMass N q₀ x) q
    hp hp1 hq hq1 ha (fun x => one_div_pos.mpr (ha₀ x)) hd
end
end Nightfall.GEv6
