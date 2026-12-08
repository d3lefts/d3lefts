import GESlowLeakActualGeneratorBudget
import GESlowLeakFixedAssignmentLower

namespace Nightfall.GEv6
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [Fintype A] [Fintype T] [DecidableEq I] [DecidableEq A]

def fixedAssignmentReadInfo (w : T → ℝ) (Q : T → (I → A) → ℝ)
    (F : Finset (I × A)) (i : I) : ℝ :=
  generatorInfo
    (childWeight (cylinderRead (FixedCylinder (fun i (x : I → A) => x i) F)) w Q true)
    (observationRows (fun x : I → A => x i)
      (childRow (cylinderRead (FixedCylinder (fun i (x : I → A) => x i) F)) Q true))

def fixedAssignmentLeakValues (n : ℕ) (w : T → ℝ) (Q : T → (I → A) → ℝ) : Set ℝ := by
  classical
  exact insert 0 (Set.range fun z : Finset (I × A) × I =>
    if z.1.card < n ∧ (∀ a, (z.2,a) ∉ z.1) ∧
        0 < cylinderMass (FixedCylinder (fun i (x : I → A) => x i) z.1) w Q
    then fixedAssignmentReadInfo w Q z.1 z.2 else 0)

def fixedAssignmentLeakMax (n : ℕ) (w : T → ℝ) (Q : T → (I → A) → ℝ) : ℝ :=
  sSup (fixedAssignmentLeakValues n w Q)

theorem fixedAssignmentLeakValues_finite (n : ℕ) (w : T → ℝ) (Q : T → (I → A) → ℝ) :
    (fixedAssignmentLeakValues n w Q).Finite := by
  classical
  unfold fixedAssignmentLeakValues
  exact (Set.finite_range _).insert _

theorem fixedAssignmentLeakMax_nonnegative (n : ℕ) (w : T → ℝ) (Q : T → (I → A) → ℝ) :
    0 ≤ fixedAssignmentLeakMax n w Q := by
  apply le_csSup (fixedAssignmentLeakValues_finite n w Q).bddAbove
  simp [fixedAssignmentLeakValues]

theorem fixedAssignmentReadInfo_le_max (n : ℕ) (w : T → ℝ) (Q : T → (I → A) → ℝ)
    (F : Finset (I × A)) (i : I) (hF : F.card < n) (hi : ∀ a, (i,a) ∉ F)
    (hm : 0 < cylinderMass (FixedCylinder (fun i (x : I → A) => x i) F) w Q) :
    fixedAssignmentReadInfo w Q F i ≤ fixedAssignmentLeakMax n w Q := by
  classical
  apply le_csSup (fixedAssignmentLeakValues_finite n w Q).bddAbove
  unfold fixedAssignmentLeakValues
  apply Set.mem_insert_of_mem
  refine ⟨(F,i), ?_⟩
  have hvalid : F.card < n ∧ (∀ a, (i,a) ∉ F) ∧
      0 < cylinderMass (FixedCylinder (fun i (x : I → A) => x i) F) w Q :=
    ⟨hF,hi,hm⟩
  exact if_pos hvalid

/-- The actual coordinate-observation minimum lies between the exact
fixed-cylinder bound and the Wyner budget of the same finite latent. -/
theorem slow_leak_actual_depth_window [Nonempty A]
    (d : ℕ) (τ η γ : ℝ) (hd : 1 ≤ d) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hη : 0 ≤ η) (hγ : 0 < γ)
    (w : T → ℝ) (P : T → I → A → ℝ)
    (hw0 : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (hp0 : ∀ x, 0 ≤ mixture w (fun θ => prodMass (P θ)) x)
    (hp1 : ∑ x, mixture w (fun θ => prodMass (P θ)) x = 1)
    (u : T → ℝ) (hu0 : ∀ θ,0 ≤ u θ) (hu1 : ∀ θ,u θ ≤ 1)
    (f : (I → A) → ℝ) (hunit : ∀ x,0 ≤ f x ∧ f x ≤ 1) (hfDeg : HasProdDegreeLE f d)
    (hf : (∑ θ,∑ x,w θ * prodMass (P θ) x * (u θ-f x)^2) ≤ η)
    (hgap : (Real.sqrt τ + Real.sqrt η)^2 ≤
      (∑ θ,w θ * u θ^2 - (∑ θ,w θ * u θ)^2) - γ) :
    let Q := fun θ => prodMass (P θ)
    let Q0 := ⌈slowLeakPrefactor d τ * (1+mutInfo P w)⌉₊
    let ρ := fixedAssignmentLeakMax Q0 w Q
    ∃ q : ℕ, IsLeast {k | ObservationCostAt (mixture w Q) d τ k} q ∧ q ≤ Q0 ∧
      0 < ρ ∧ 2*γ/ρ ≤ (q:ℝ) := by
  let Q := fun θ => prodMass (P θ)
  let Q0 := ⌈slowLeakPrefactor d τ * (1+mutInfo P w)⌉₊
  let ρ := fixedAssignmentLeakMax Q0 w Q
  have hbudget : ObservationCostAt (mixture w Q) d τ Q0 :=
    slow_leak_actual_generator_budget (mixture w Q) hp0 hp1 w P hw0 hw1 hP0 hP1
      (fun _ => rfl) d hd τ hτ hτ1
  have hQ0 : ∀ θ x, 0 ≤ Q θ x := by
    intro θ x
    change 0 ≤ prodMass (P θ) x
    unfold prodMass
    exact Finset.prod_nonneg fun i _ => hP0 θ i (x i)
  have hQ1 : ∀ θ, ∑ x,Q θ x = 1 := fun θ => prodMass_total (P θ) (hP1 θ)
  exact slow_leak_minimum_from_fixed_assignments d Q0 τ η ρ γ w Q hw0 hw1 hQ0 hQ1
    hbudget (fixedAssignmentLeakMax_nonnegative Q0 w Q) hγ hη hτ.le
    (fun F i hF hi hm => fixedAssignmentReadInfo_le_max Q0 w Q F i hF hi hm)
    u hu0 hu1 f hunit hfDeg hf hgap

end
end Nightfall.GEv6
