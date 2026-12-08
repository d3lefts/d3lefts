import GESlowLeakObservationCost
import GECylinderCanonicalCap

namespace Nightfall.GEv6
open Finset
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A T : Type} [Fintype I] [Fintype A] [Fintype T] [DecidableEq I] [DecidableEq A]

/-- The lower half of §7.3 in the original coordinate model: the actual
minimum universally sufficient observation depth obeys the information
rate bound under the canonical hereditary cap. -/
theorem slow_leak_minimum_from_fixed_assignments
    (d n : ℕ) (τ η ρ γ : ℝ)
    (w : T → ℝ) (Q : T → (I → A) → ℝ)
    (hw0 : ∀ t,0 ≤ w t) (hw1 : ∑ t,w t = 1)
    (hQ0 : ∀ t x,0 ≤ Q t x) (hQ1 : ∀ t,∑ x,Q t x = 1)
    (hbudget : ObservationCostAt (mixture w Q) d τ n)
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hcap : ∀ (F : Finset (I × A)) (i : I), F.card < n →
      (∀ a, (i,a) ∉ F) →
      0 < cylinderMass (FixedCylinder (fun i (x : I → A) => x i) F) w Q →
      generatorInfo
        (childWeight (cylinderRead (FixedCylinder (fun i (x : I → A) => x i) F)) w Q true)
        (observationRows (fun x : I → A => x i)
          (childRow (cylinderRead (FixedCylinder (fun i (x : I → A) => x i) F)) Q true)) ≤ ρ)
    (u : T → ℝ) (hu0 : ∀ t,0 ≤ u t) (hu1 : ∀ t,u t ≤ 1)
    (f : (I → A) → ℝ) (hunit : ∀ x,0 ≤ f x ∧ f x ≤ 1) (hd : HasProdDegreeLE f d)
    (hf : (∑ t,∑ x,w t * Q t x * (u t-f x)^2) ≤ η)
    (hgap : (Real.sqrt τ + Real.sqrt η)^2 ≤
      (∑ t,w t * u t^2 - (∑ t,w t * u t)^2) - γ) :
    ∃ q : ℕ, IsLeast {k | ObservationCostAt (mixture w Q) d τ k} q ∧ q ≤ n ∧
      0 < ρ ∧ 2*γ/ρ ≤ (q:ℝ) := by
  apply slow_leak_minimum_observation d n τ η ρ γ w Q hw0 hw1 hQ0 hQ1 hbudget
    hρ hγ hη hτ ?_ u hu0 hu1 f hunit hd hf hgap
  intro q hqn r hfit
  apply canonical_fixed_cylinder_cap_reaches_tree (fun i (x : I → A) => x i) q w Q hρ
    hw1 hQ0 (fun t _ => hQ1 t) ?_ r hfit
  intro F i hF
  exact hcap F i (hF.trans_le hqn)

end
end Nightfall.GEv6
