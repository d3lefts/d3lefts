import GECylinderRepeatedRead

namespace Nightfall.GEv6
open Finset
noncomputable section

variable {X T I A : Type} [Fintype X] [Fintype T] [Fintype A]
  [DecidableEq I] [DecidableEq A]

def FixedCylinder (obs : I → X → A) (F : Finset (I × A)) (x : X) : Prop :=
  ∀ p ∈ F, obs p.1 x = p.2

theorem fixed_cylinder_insert (obs : I → X → A) (F : Finset (I × A)) (i : I) (a : A) :
    FixedCylinder obs (insert (i,a) F) =
      (fun x => FixedCylinder obs F x ∧ obs i x = a) := by
  funext x
  apply propext
  constructor
  · intro h
    exact ⟨fun p hp => h p (Finset.mem_insert_of_mem hp),h (i,a) (Finset.mem_insert_self _ _)⟩
  · rintro ⟨hf,hi⟩ p hp
    rcases Finset.mem_insert.mp hp with e|e
    · subst p; exact hi
    · exact hf p e

/-- A uniform cap on every positive fixed-coordinate cylinder and every
as-yet unfixed coordinate gives the actual recursive adaptive-read cap.
Repeated observations require no premise, including on dependent output laws. -/
theorem fixed_cylinder_cap_implies_reachable (obs : I → X → A)
    (N : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (w : T → ℝ) (Q : T → X → ℝ)
    (hcap : ∀ (F : Finset (I × A)) (i : I) (v : T → ℝ) (R : T → X → ℝ),
      F.card < N → (∀ a, (i,a) ∉ F) →
      0 < cylinderMass (FixedCylinder obs F) w Q →
      CylinderJoint (FixedCylinder obs F) w Q v R →
      generatorInfo v (observationRows (obs i) R) ≤ ρ) :
    ∀ (r : ReadTree I A) (n : ℕ) (F : Finset (I × A)) (v : T → ℝ) (R : T → X → ℝ),
      Fits n r → F.card + n ≤ N →
      0 < cylinderMass (FixedCylinder obs F) w Q →
      CylinderJoint (FixedCylinder obs F) w Q v R →
      (∑ t, v t = 1) → (∀ t x, 0 ≤ R t x) →
      (∀ t, v t ≠ 0 → ∑ x, R t x = 1) →
      reachableReadLeak obs ρ v R r := by
  intro r
  induction r with
  | stop b =>
    intro n F v R hfit hN hF hj hv hR hR1
    trivial
  | read i next ih =>
    intro n F v R hfit hN hF hj hv hR hR1
    cases n with
    | zero => exact False.elim hfit
    | succ n =>
      change ∀ a, Fits n (next a) at hfit
      constructor
      · by_cases hmem : ∃ a, (i,a) ∈ F
        · obtain ⟨a,ha⟩ := hmem
          rw [fixed_cylinder_read_info_zero (FixedCylinder obs F) w Q v R hj hv hR1
            (obs i) a (fun x hx => hx (i,a) ha)]
          exact hρ
        · exact hcap F i v R (by omega) (fun a ha => hmem ⟨a,ha⟩) hF hj
      · intro a ha
        have hi := fixed_cylinder_insert obs F i a
        have hm := cylinder_observation_mass (FixedCylinder obs F) w Q v R hj (obs i) a
        rw [← hi] at hm
        have hp : 0 < cylinderMass (FixedCylinder obs (insert (i,a) F)) w Q := by
          have he := (eq_div_iff hF.ne').1 hm
          rw [← he]
          exact mul_pos ha hF
        have hj' := cylinder_joint_child (FixedCylinder obs F) w Q v R hj hF.ne' hR (obs i) a
        rw [← hi] at hj'
        have hcard : (insert (i,a) F).card ≤ F.card + 1 := Finset.card_insert_le _ _
        apply ih a n (insert (i,a) F) _ _ (hfit a) (by omega) hp hj'
        · exact child_weight_total (obs i) v R a ha.ne'
        · exact child_row_nonnegative (obs i) R hR a
        · intro t ht
          apply conditional_total
          intro hzero
          exact ht (by simp [childWeight,hzero])

end
end Nightfall.GEv6
