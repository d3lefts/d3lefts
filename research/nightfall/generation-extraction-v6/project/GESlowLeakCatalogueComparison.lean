import GESlowLeakLiteralWynerLeaf
import GESlowLeakCanonicalInfoWitness

namespace Nightfall.GEv6
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [Fintype A] [Fintype T] [DecidableEq I] [DecidableEq A]

/-- Catalogue interface at the fixed source and class. The printed manuscript
imports the complete external catalogue: its rule validity and membership
facts are explicit here, not new axioms. The exact Lemma I profile is checked
on the actual finite latent and legal fixed cylinders. -/
theorem slow_leak_catalogue_comparison [Nonempty A]
    (d : ℕ) (τ η : ℝ) (hd : 1 ≤ d) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 ≤ η)
    (w : T → ℝ) (P : T → I → A → ℝ)
    (hw0 : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (u : T → ℝ) (hu0 : ∀ θ, 0 ≤ u θ) (hu1 : ∀ θ,u θ ≤ 1)
    (f : (I → A) → ℝ) (hunit : ∀ x,0 ≤ f x ∧ f x ≤ 1) (hfDeg : HasProdDegreeLE f d)
    (hf : (∑ θ,∑ x,w θ * prodMass (P θ) x * (u θ-f x)^2) ≤ η)
    (gamma : ℝ) (hγ : 0 < gamma)
    (hmargin : gamma = (∑ θ,w θ * u θ^2 - (∑ θ,w θ * u θ)^2) -
      (Real.sqrt τ+Real.sqrt η)^2)
    (cert : ℕ) (upper : Set ℕ) (lower : ℝ → Set ℕ)
    (hcert : IsLeast upper cert)
    (hsound : ∀ k ∈ upper, ObservationCostAt (mixture w (fun θ => prodMass (P θ))) d τ k)
    (hWyner : ⌈slowLeakBudgetPolynomial d (1/τ) *
      (1+wynerGen (mixture w (fun θ => prodMass (P θ))))⌉₊ ∈ upper)
    (hLemmaI : ∀ δ k, 0 ≤ δ →
      (∀ m < k, (∑ j ∈ range m, fixedAssignmentLeakMax (j+1) w
        (fun θ => prodMass (P θ))) <
        2*((∑ θ,w θ*u θ^2-(∑ θ,w θ*u θ)^2)-(Real.sqrt δ+Real.sqrt η)^2)) →
      k ∈ lower δ) :
    let Q := fun θ => prodMass (P θ)
    let A0 := slowLeakBudgetPolynomial d (1/τ)
    let J0 := mutInfo P w
    let Q0 := ⌈A0*(1+J0)⌉₊
    let ρ := fixedAssignmentLeakMax Q0 w Q
    ∃ q : ℕ, IsLeast {k | ObservationCostAt (mixture w Q) d τ k} q ∧
      0 < ρ ∧ 2*gamma/ρ ≤ (q:ℝ) ∧ q ≤ cert ∧ cert ≤ Q0 ∧
      ∀ (M S : ℝ) (info : ℕ), 1 ≤ M → 1 ≤ S → J0*ρ ≤ M*gamma →
        IsGreatest (lower (τ/S)) info →
        (cert:ℝ) ≤ (A0+1)*(1+M)*(1+(info:ℝ)) := by
  let Q := fun θ => prodMass (P θ)
  let A0 := slowLeakBudgetPolynomial d (1/τ)
  let J0 := mutInfo P w
  let Q0 := ⌈A0*(1+J0)⌉₊
  let ρ := fixedAssignmentLeakMax Q0 w Q
  obtain ⟨hJ,hCW⟩ := actual_finite_generator_wyner_upper (mixture w Q) w P
    hw0 hw1 hP0 hP1 (fun _ => rfl)
  have hA0 : 0 ≤ A0 := by
    dsimp [A0,slowLeakBudgetPolynomial]
    positivity
  have hc : cert ≤ Q0 := (hcert.2 hWyner).trans
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left (add_le_add (show (1:ℝ) ≤ 1 from le_rfl) hCW) hA0))
  have hQ0 : ∀ θ x, 0 ≤ Q θ x := by
    intro θ x
    change 0 ≤ prodMass (P θ) x
    unfold prodMass
    exact Finset.prod_nonneg fun i _ => hP0 θ i (x i)
  have hQ1 : ∀ θ, ∑ x,Q θ x = 1 := fun θ => prodMass_total (P θ) (hP1 θ)
  have hgap : (Real.sqrt τ+Real.sqrt η)^2 ≤
      (∑ θ,w θ*u θ^2-(∑ θ,w θ*u θ)^2)-gamma := by linarith
  obtain ⟨q,hq,hq0,hρ,hlo⟩ :=
    slow_leak_minimum_from_fixed_assignments d Q0 τ η ρ gamma w Q hw0 hw1 hQ0 hQ1
      (observation_cost_weaken_73 (mixture w Q) d τ hc (hsound cert hcert.1))
      (fixedAssignmentLeakMax_nonnegative Q0 w Q) hγ hη hτ.le
      (fun F i hF hi hm => fixedAssignmentReadInfo_le_max Q0 w Q F i hF hi hm)
      u hu0 hu1 f hunit hfDeg hf hgap
  refine ⟨q,hq,hρ,hlo,hq.2 (hsound cert hcert.1),hc,?_⟩
  intro M S info hM hS hprod hinfo
  have hqs : (q:ℝ) ≤ (Q0:ℝ) := by exact_mod_cast hq0
  have hthr := hlo.trans hqs
  have hγ' : gamma ≤ (∑ θ,w θ*u θ^2-(∑ θ,w θ*u θ)^2) -
      (Real.sqrt (τ/S)+Real.sqrt η)^2 := by
    rw [hmargin]
    exact slow_leak_rescaled_witness τ η S _ hτ.le hη hS
  apply slow_leak_certificate_comparison_admitted
    (fun j => fixedAssignmentLeakMax (j+1) w Q) Q0 info cert A0 J0 M ρ gamma
    hA0 hM hρ hγ hthr
    (fun j hj => fixedAssignmentLeakMax_mono w Q (by omega)) hc rfl
    (mul_nonneg hA0 (by change 0 ≤ 1+mutInfo P w; linarith)) hprod
  intro k hk
  apply hinfo.2
  apply hLemmaI (τ/S) k (div_nonneg hτ.le (by linarith))
  intro m hm
  exact (hk m hm).trans_le (by linarith)

end
end Nightfall.GEv6
