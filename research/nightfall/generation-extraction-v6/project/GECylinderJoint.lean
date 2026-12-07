import GEReachableReadLeak

namespace Nightfall.GEv6
open Finset
noncomputable section

variable {X T A : Type*} [Fintype X] [Fintype T] [Fintype A] [DecidableEq A]

noncomputable def cylinderMass (C : X → Prop) (w : T → ℝ) (Q : T → X → ℝ) : ℝ := by
  classical
  exact ∑ x, if C x then mixture w Q x else 0

/-- The posterior is tracked by its joint mass, not by conditional
rows at zero-weight latent states. -/
def CylinderJoint (C : X → Prop) (w : T → ℝ) (Q : T → X → ℝ)
    (v : T → ℝ) (R : T → X → ℝ) : Prop := by
  classical
  exact ∀ t x, v t * R t x =
    (if C x then w t * Q t x else 0) / cylinderMass C w Q

theorem child_joint_mass (c : X → A) (v : T → ℝ) (R : T → X → ℝ)
    (hR : ∀ t x, 0 ≤ R t x) (a : A) (t : T) (x : X) :
    childWeight c v R a t * childRow c R a t x =
      (if c x = a then v t * R t x else 0) / sliceMass c (mixture v R) a := by
  unfold childWeight childRow
  rw [show (v t * sliceMass c (R t) a / sliceMass c (mixture v R) a) *
    conditionalMass c (R t) a x =
    (v t * (sliceMass c (R t) a * conditionalMass c (R t) a x)) /
      sliceMass c (mixture v R) a by ring]
  rw [slice_times_conditional c (R t) (hR t)]
  by_cases h : c x = a <;> simp [h]

theorem mixture_of_cylinder_joint (C : X → Prop) (w : T → ℝ) (Q : T → X → ℝ)
    (v : T → ℝ) (R : T → X → ℝ) (h : CylinderJoint C w Q v R) (x : X) :
    mixture v R x = (@ite ℝ (C x) (Classical.propDecidable _) (mixture w Q x) 0) /
      cylinderMass C w Q := by
  classical
  change ∀ t x, v t * R t x =
    (if C x then w t * Q t x else 0) / cylinderMass C w Q at h
  unfold mixture
  rw [Finset.sum_congr rfl (fun t _ => h t x),← Finset.sum_div]
  by_cases hx : C x <;> simp [hx]

theorem cylinder_observation_mass (C : X → Prop) (w : T → ℝ) (Q : T → X → ℝ)
    (v : T → ℝ) (R : T → X → ℝ) (h : CylinderJoint C w Q v R)
    (c : X → A) (a : A) :
    sliceMass c (mixture v R) a =
      cylinderMass (fun x => C x ∧ c x = a) w Q / cylinderMass C w Q := by
  classical
  unfold sliceMass cylinderMass
  simp_rw [mixture_of_cylinder_joint C w Q v R h]
  change (∑ x, if c x = a then (if C x then mixture w Q x else 0) /
      cylinderMass C w Q else 0) =
    (∑ x, if C x ∧ c x = a then mixture w Q x else 0) / cylinderMass C w Q
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hc : C x <;> by_cases ha : c x = a <;> simp [hc,ha]

theorem cylinder_joint_child (C : X → Prop) (w : T → ℝ) (Q : T → X → ℝ)
    (v : T → ℝ) (R : T → X → ℝ) (h : CylinderJoint C w Q v R)
    (hc : cylinderMass C w Q ≠ 0) (hR : ∀ t x, 0 ≤ R t x)
    (c : X → A) (a : A) :
    CylinderJoint (fun x => C x ∧ c x = a) w Q (childWeight c v R a) (childRow c R a) := by
  classical
  change ∀ t x, v t * R t x =
    (if C x then w t * Q t x else 0) / cylinderMass C w Q at h
  intro t x
  rw [child_joint_mass c v R hR,cylinder_observation_mass C w Q v R h,h t x]
  by_cases hx : C x <;> by_cases ha : c x = a <;> simp only [hx,ha,true_and,and_false, false_and,ite_true,ite_false,zero_div]
  by_cases hzero : cylinderMass (fun x => C x ∧ c x = a) w Q = 0
  · simp [hzero]
  · field_simp

end
end Nightfall.GEv6
