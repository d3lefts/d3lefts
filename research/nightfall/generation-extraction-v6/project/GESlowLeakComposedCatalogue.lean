import GESlowLeakLiteralInformationCatalogue

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.RowBound Nightfall.Route1Polylog
open Nightfall.ProductSpace.Mixture Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.Transfer Nightfall.ProductSpace.Influence
noncomputable section
variable {I A T : Type} [Fintype I] [Fintype A] [Fintype T]
  [DecidableEq I] [DecidableEq A] [Nonempty A]

/-- The resolved leaf (L0) queries nothing. The stopping test quantifies over
the entire target class and the leaf value is its target's posterior mean. -/
theorem resolved_rule_observation_cost (p : (I → A) → ℝ) (d : ℕ) (τ : ℝ)
    (hr : ∀ f : (I → A) → ℝ, (∀ x,0 ≤ f x ∧ f x≤1) → HasProdDegreeLE f d →
      (∑ x,p x*(f x-∑ y,p y*f y)^2) ≤ τ) : ObservationCostAt p d τ 0 := by
  intro f hb hd
  refine ⟨.stop (∑ y,p y*f y),trivial,?_⟩
  rw [treeLoss_eq_original_mse]
  exact hr f hb hd

/-- Compose the exact R0/L1 upper calculus with the all-finite-latent
information rule. The remaining cited rules are explicit hypotheses; this
does not substitute a narrower minimum or maximum for the full catalogue. -/
theorem slow_leak_with_literal_catalogue_rules
    (d : ℕ) (τ η : ℝ) (hd : 1 ≤ d) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 ≤ η)
    (w : T → ℝ) (P : T → I → A → ℝ)
    (hw0 : ∀ θ,0 ≤ w θ) (hw1 : ∑ θ,w θ=1)
    (hP0 : ∀ θ i a,0 ≤ P θ i a) (hP1 : ∀ θ i,∑ a,P θ i a=1)
    (u : T → ℝ) (hu0 : ∀ θ,0 ≤ u θ) (hu1 : ∀ θ,u θ≤1)
    (f : (I → A) → ℝ) (hb : ∀ x,0 ≤ f x ∧ f x≤1) (hdeg : HasProdDegreeLE f d)
    (hf : (∑ θ,∑ x,w θ*prodMass (P θ) x*(u θ-f x)^2) ≤ η)
    (γ : ℝ) (hγ : 0 < γ)
    (hgap : γ=(∑ θ,w θ*u θ^2-(∑ θ,w θ*u θ)^2)-(Real.sqrt τ+Real.sqrt η)^2)
    (extraUpper : ((I → A) → ℝ) → ℝ → ℕ → Prop)
    (hs : ∀ p δ n, extraUpper p δ n → ObservationCostAt p d δ n)
    (extraLower : ℝ → Set ℕ) :
    let Q := fun θ => prodMass (P θ)
    let p := mixture w Q
    let A0 := slowLeakBudgetPolynomial d (1/τ)
    let J0 := mutInfo P w
    let Q0 := ⌈A0*(1+J0)⌉₊
    let ρ := fixedAssignmentLeakMax Q0 w Q
    ∃ (cert q : ℕ),
      IsLeast {k | RestrictionWynerCertificate d extraUpper p τ k} cert ∧
      IsLeast {k | ObservationCostAt p d τ k} q ∧
      0 < ρ ∧ 2*γ/ρ ≤ (q:ℝ) ∧ q ≤ cert ∧ cert ≤ Q0 ∧
      ∀ (M S : ℝ) (info : ℕ), 1 ≤ M → 1 ≤ S → J0*ρ ≤ M*γ →
        IsGreatest ({k | LiteralInformationRate p d (τ/S) k} ∪ extraLower (τ/S)) info →
        (cert:ℝ) ≤ (A0+1)*(1+M)*(1+(info:ℝ)) := by
  let Q := fun θ => prodMass (P θ)
  let p := mixture w Q
  have hQ0 : ∀ θ x, 0 ≤ Q θ x := by
    intro θ x
    change 0 ≤ prodMass (P θ) x
    unfold prodMass
    exact Finset.prod_nonneg fun i _ => hP0 θ i (x i)
  have hQ1 : ∀ θ, ∑ x,Q θ x=1 := fun θ => prodMass_total (P θ) (hP1 θ)
  have hp0 (x : I → A) : 0 ≤ p x :=
    Finset.sum_nonneg fun θ _ => mul_nonneg (hw0 θ) (hQ0 θ x)
  have hp1 : ∑ x,p x=1 := by
    change ∑ x,∑ θ,w θ*Q θ x=1
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hQ1,mul_one,hw1]
  obtain ⟨cert,hcert,_,_⟩ := restriction_wyner_certificate_minimum d hd extraUpper hs p hp0 hp1 τ hτ hτ1
  let upper := {k | RestrictionWynerCertificate d extraUpper p τ k}
  let lower := fun δ => {k | LiteralInformationRate p d δ k} ∪ extraLower δ
  have hsound : ∀ k ∈ upper, ObservationCostAt p d τ k := fun _ hk =>
    restriction_wyner_certificate_sound d hd extraUpper hs hk
  have hwyner : wynerLeafCharge p d τ ∈ upper :=
    RestrictionWynerCertificate.leaf p τ hp0 hp1 hτ hτ1
  have hI : ∀ δ k, 0 ≤ δ →
      (∀ m < k, (∑ j ∈ range m,fixedAssignmentLeakMax (j+1) w Q) <
        2*((∑ θ,w θ*u θ^2-(∑ θ,w θ*u θ)^2)-(Real.sqrt δ+Real.sqrt η)^2)) → k ∈ lower δ := by
    intro δ k _ hk
    exact Or.inl (.witness w Q u f η k hw0 hw1 hQ0 hQ1 rfl hu0 hu1 hb hdeg hη hf hk)
  obtain ⟨q,hq,hrest⟩ := slow_leak_catalogue_comparison d τ η hd hτ hτ1 hη w P
    hw0 hw1 hP0 hP1 u hu0 hu1 f hb hdeg hf γ hγ hgap
    cert upper lower hcert hsound hwyner hI
  exact ⟨cert,q,hcert,hq,hrest⟩

end
end Nightfall.GEv6
