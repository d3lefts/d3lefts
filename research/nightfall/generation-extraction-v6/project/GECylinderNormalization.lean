import GECylinderHereditaryCap

namespace Nightfall.GEv6
open Finset
noncomputable section

variable {X T A : Type*} [Fintype X] [Fintype T] [Fintype A] [DecidableEq A]

theorem fixed_cylinder_root_mass (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∑ t, w t = 1) (hQ : ∀ t, w t ≠ 0 → ∑ x, Q t x = 1) :
    cylinderMass (fun (_ : X) => True) w Q = 1 := by
  unfold cylinderMass mixture
  simp only [ite_true]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ = ∑ t, w t := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : w t = 0
      · simp [ht]
      · simp [hQ t ht]
    _ = 1 := hw

theorem fixed_cylinder_root_joint (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∑ t, w t = 1) (hQ : ∀ t, w t ≠ 0 → ∑ x, Q t x = 1) :
    CylinderJoint (fun (_ : X) => True) w Q w Q := by
  intro t x
  simp only [ite_true,fixed_cylinder_root_mass w Q hw hQ,div_one]

theorem cylinder_normalized_read_info_unique (C : X → Prop)
    (w : T → ℝ) (Q : T → X → ℝ)
    (v v' : T → ℝ) (R R' : T → X → ℝ)
    (h : CylinderJoint C w Q v R) (h' : CylinderJoint C w Q v' R')
    (hR : ∀ t, v t ≠ 0 → ∑ x, R t x = 1)
    (hR' : ∀ t, v' t ≠ 0 → ∑ x, R' t x = 1)
    (c : X → A) :
    generatorInfo v (observationRows c R) = generatorInfo v' (observationRows c R') := by
  classical
  have hJ (t : T) (x : X) : v t * R t x = v' t * R' t x := (h t x).trans (h' t x).symm
  have total (v₀ : T → ℝ) (R₀ : T → X → ℝ)
      (hn : ∀ t, v₀ t ≠ 0 → ∑ x, R₀ t x = 1) (t : T) :
      (∑ x, v₀ t * R₀ t x) = v₀ t := by
    rw [← Finset.mul_sum]
    by_cases ht : v₀ t = 0 <;> simp [ht,hn]
  have hv : v = v' := by
    funext t
    rw [← total v R hR t,← total v' R' hR' t]
    exact Finset.sum_congr rfl (fun x _ => hJ t x)
  subst v'
  have hrow (t : T) (ht : v t ≠ 0) : R t = R' t := by
    funext x
    exact mul_left_cancel₀ ht (hJ t x)
  have hm : mixture v R = mixture v R' := by
    funext x
    exact Finset.sum_congr rfl (fun t _ => hJ t x)
  unfold generatorInfo
  rw [observation_mixture,observation_mixture,hm]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : v t = 0
  · simp [ht]
  · have he : observationRows c R t = observationRows c R' t := by
      unfold observationRows
      rw [hrow t ht]
    rw [he]

end
end Nightfall.GEv6
