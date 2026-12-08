import GESlowLeakRuleBindings

namespace Nightfall.GEv6
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [Fintype A] [Fintype T] [DecidableEq I] [DecidableEq A]

/-- The scoped slow-leak comparison with the actual L1 and actual Lemma I
rules installed. The other derivations of the cited catalogue are imported
through their declared structural charges, not constructed using Obs. -/
theorem slow_leak_comparison_bound_rules [Nonempty A]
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
    (upperOther : Set ℕ) (lowerOther : ℝ → Set ℕ)
    (hOther : ∀ k ∈ upperOther, ObservationCostAt
      (mixture w (fun θ => prodMass (P θ))) d τ k) :
    let Q := fun θ => prodMass (P θ)
    let p := mixture w Q
    let A0 := slowLeakBudgetPolynomial d (1/τ)
    let J0 := mutInfo P w
    let Q0 := ⌈A0*(1+J0)⌉₊
    let ρ := fixedAssignmentLeakMax Q0 w Q
    let margin := fun δ : ℝ => (∑ θ,w θ*u θ^2-(∑ θ,w θ*u θ)^2) -
      (Real.sqrt δ+Real.sqrt η)^2
    ∃ q cert : ℕ, IsLeast {k | ObservationCostAt p d τ k} q ∧
      IsLeast {k | WithWynerLeaf p d τ upperOther k} cert ∧
      0 < ρ ∧ 2*gamma/ρ ≤ (q:ℝ) ∧ q ≤ cert ∧ cert ≤ Q0 ∧
      ∀ (M S : ℝ) (info : ℕ), 1 ≤ M → 1 ≤ S → J0*ρ ≤ M*gamma →
        IsGreatest ({k | actualInformationWitness w Q (margin (τ/S)) k} ∪
          lowerOther (τ/S)) info →
        (cert:ℝ) ≤ (A0+1)*(1+M)*(1+(info:ℝ)) := by
  let Q := fun θ => prodMass (P θ)
  let p := mixture w Q
  let margin := fun δ : ℝ => (∑ θ,w θ*u θ^2-(∑ θ,w θ*u θ)^2) -
    (Real.sqrt δ+Real.sqrt η)^2
  have hQ0 (θ : T) (x : I → A) : 0 ≤ Q θ x :=
    Finset.prod_nonneg fun i _ => hP0 θ i (x i)
  have hQ1 (θ : T) : ∑ x, Q θ x = 1 := prodMass_total (P θ) (hP1 θ)
  have hp0 (x : I → A) : 0 ≤ p x :=
    Finset.sum_nonneg fun θ _ => mul_nonneg (hw0 θ) (hQ0 θ x)
  have hp1 : ∑ x, p x = 1 := by
    change (∑ x, ∑ θ, w θ * Q θ x) = 1
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, hQ1, mul_one] using hw1
  obtain ⟨cert,hcert,_,_⟩ :=
    wyner_catalogue_has_sound_least p d τ upperOther hp0 hp1 hd hτ hτ1 hOther
  have hSound : ∀ k ∈ {k | WithWynerLeaf p d τ upperOther k},
      ObservationCostAt p d τ k := by
    intro k hk
    change WithWynerLeaf p d τ upperOther k at hk
    cases hk with
    | wyner => exact slow_leak_polynomial_wyner_leaf p hp0 hp1 d hd τ hτ hτ1
    | imported himp => exact hOther _ himp
  let lower : ℝ → Set ℕ := fun δ =>
    {k | actualInformationWitness w Q (margin δ) k} ∪ lowerOther δ
  have hLower (δ : ℝ) (k : ℕ) (_ : 0 ≤ δ)
      (hk : ∀ m < k, (∑ j ∈ range m, fixedAssignmentLeakMax (j+1) w Q) <
        2*(margin δ)) : k ∈ lower δ := Or.inl hk
  have hW : wynerLeafCharge p d τ ∈ {k | WithWynerLeaf p d τ upperOther k} :=
    WithWynerLeaf.wyner
  obtain ⟨q,hq,hρ,hlo,hqc,hc,hcompare⟩ :=
    slow_leak_catalogue_comparison d τ η hd hτ hτ1 hη w P hw0 hw1 hP0 hP1
      u hu0 hu1 f hunit hfDeg hf gamma hγ hmargin cert
      {k | WithWynerLeaf p d τ upperOther k} lower hcert hSound hW hLower
  exact ⟨q,cert,hq,hcert,hρ,hlo,hqc,hc,hcompare⟩

end
end Nightfall.GEv6
