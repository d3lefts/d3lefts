import GECylinderNormalization
import GECylinderNormalizedCap

namespace Nightfall.GEv6
open Finset
noncomputable section

variable {X T I A : Type} [Fintype X] [Fintype T] [Fintype A]
  [DecidableEq I] [DecidableEq A]

noncomputable def cylinderRead (C : X → Prop) (x : X) : Bool := by
  classical
  exact if C x then true else false

theorem cylinder_read_true_iff (C : X → Prop) (x : X) :
    cylinderRead C x = true ↔ C x := by
  classical
  by_cases h : C x <;> simp [cylinderRead,h]

theorem canonical_cylinder_joint (C : X → Prop) (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∑ t, w t = 1) (hQ0 : ∀ t x, 0 ≤ Q t x)
    (hQ1 : ∀ t, w t ≠ 0 → ∑ x, Q t x = 1) :
    CylinderJoint C w Q (childWeight (cylinderRead C) w Q true)
      (childRow (cylinderRead C) Q true) := by
  have hC : (fun x => True ∧ cylinderRead C x = true) = C := by
    funext x
    apply propext
    exact ⟨fun h => (cylinder_read_true_iff C x).1 h.2,
      fun h => ⟨trivial,(cylinder_read_true_iff C x).2 h⟩⟩
  have h0 := fixed_cylinder_root_mass w Q hw hQ1
  have hj := fixed_cylinder_root_joint w Q hw hQ1
  have hc := cylinder_joint_child (fun (_ : X) => True) w Q w Q hj
    (by rw [h0]; exact one_ne_zero) hQ0 (cylinderRead C) true
  rw [hC] at hc
  exact hc

theorem canonical_cylinder_active_row_total (C : X → Prop) (w : T → ℝ) (Q : T → X → ℝ)
    (t : T) (ht : childWeight (cylinderRead C) w Q true t ≠ 0) :
    ∑ x, childRow (cylinderRead C) Q true t x = 1 := by
  apply conditional_total
  intro hzero
  exact ht (by simp [childWeight,hzero])

/-- The manuscript's cap on actual fixed-assignment posteriors suffices;
no hypothesis about arbitrary rows off the positive latent support is needed. -/
theorem canonical_fixed_cylinder_cap_reaches_tree (obs : I → X → A) (n : ℕ)
    (w : T → ℝ) (Q : T → X → ℝ) (hρ : 0 ≤ ρ)
    (hw : ∑ t, w t = 1) (hQ0 : ∀ t x, 0 ≤ Q t x)
    (hQ1 : ∀ t, w t ≠ 0 → ∑ x, Q t x = 1)
    (hcap : ∀ (F : Finset (I × A)) (i : I), F.card < n →
      (∀ a, (i,a) ∉ F) → 0 < cylinderMass (FixedCylinder obs F) w Q →
      generatorInfo (childWeight (cylinderRead (FixedCylinder obs F)) w Q true)
        (observationRows (obs i) (childRow (cylinderRead (FixedCylinder obs F)) Q true)) ≤ ρ)
    (r : ReadTree I A) (hfit : Fits n r) :
    reachableReadLeak obs ρ w Q r := by
  have hroot : FixedCylinder obs (∅ : Finset (I × A)) = (fun (_ : X) => True) := by
    funext x
    simp [FixedCylinder]
  refine normalized_fixed_cylinder_cap_implies_reachable obs n ρ hρ w Q ?_
    r n ∅ w Q hfit (by simp) ?_ ?_ hw hQ0 hQ1
  · intro F i v R hF hnew hmass hj hR
    let C := FixedCylinder obs F
    have hj' := canonical_cylinder_joint C w Q hw hQ0 hQ1
    have he := cylinder_normalized_read_info_unique C w Q v
      (childWeight (cylinderRead C) w Q true) R (childRow (cylinderRead C) Q true)
      hj hj' hR (canonical_cylinder_active_row_total C w Q) (obs i)
    exact he.trans_le (hcap F i hF hnew hmass)
  · rw [hroot,fixed_cylinder_root_mass w Q hw hQ1]
    exact zero_lt_one
  · rw [hroot]
    exact fixed_cylinder_root_joint w Q hw hQ1

end
end Nightfall.GEv6
