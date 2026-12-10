import GEv61CoreCertificate
import GESlowLeakCatalogueComparison

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.RowBound Nightfall.Route1Polylog
open Nightfall.ProductSpace.Transfer Nightfall.ProductSpace.Mixture
noncomputable section

/-- v6.1 Theorem 7.3: exact upper and lower measures, with no additional
catalogue membership or soundness hypotheses. The rescaled lower witness
is the maximum over all finite latent witnesses. -/
theorem slow_leak_core_v61 (M : CoreSpace) {T : Type} [Fintype T]
    (d : ℕ) (τ η : ℝ) (hd : 1 ≤ d) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 ≤ η)
    (w : T → ℝ) (P : T → M.I → M.A → ℝ)
    (hw0 : ∀ θ,0 ≤ w θ) (hw1 : ∑ θ,w θ=1)
    (hP0 : ∀ θ i a,0 ≤ P θ i a) (hP1 : ∀ θ i,∑ a,P θ i a=1)
    (u : T → ℝ) (hu0 : ∀ θ,0 ≤ u θ) (hu1 : ∀ θ,u θ≤1)
    (f : (M.I → M.A) → ℝ) (hb : ∀ x,0 ≤ f x ∧ f x≤1) (hdeg : HasProdDegreeLE f d)
    (hf : (∑ θ,∑ x,w θ*prodMass (P θ) x*(u θ-f x)^2) ≤ η)
    (γ : ℝ) (hγ : 0 < γ)
    (hgap : γ=(∑ θ,w θ*u θ^2-(∑ θ,w θ*u θ)^2)-(Real.sqrt τ+Real.sqrt η)^2) :
    let Q := fun θ => prodMass (P θ)
    let p := mixture w Q
    let A0 := slowLeakBudgetPolynomial d (1/τ)
    let J0 := mutInfo P w
    let Q0 := ⌈A0*(1+J0)⌉₊
    let ρ := fixedAssignmentLeakMax Q0 w Q
    ∃ (cert q info : ℕ),
      IsLeast {k | CoreCertificate M p d τ k} cert ∧
      IsLeast {k | ObservationCostAt p d τ k} q ∧
      IsGreatest {k | LiteralInformationRate p d τ k} info ∧
      info ≤ q ∧ 0 < ρ ∧ 2*γ/ρ ≤ (q:ℝ) ∧ q ≤ cert ∧ cert ≤ Q0 ∧
      (∀ K : ℝ, 1 ≤ K → J0*ρ ≤ K*γ →
        (cert:ℝ) ≤ (A0+1)*(1+K)*(1+(info:ℝ))) ∧
      (∀ K S : ℝ, 1 ≤ K → 1 ≤ S → J0*ρ ≤ K*γ →
        ∃ info' : ℕ, IsGreatest {k | LiteralInformationRate p d (τ/S) k} info' ∧
          (cert:ℝ) ≤ (A0+1)*(1+K)*(1+(info':ℝ))) := by
  let Q := fun θ => prodMass (P θ)
  let p := mixture w Q
  have hQ0 : ∀ θ x, 0 ≤ Q θ x := by
    intro θ x
    unfold Q prodMass
    exact Finset.prod_nonneg fun i _ => hP0 θ i (x i)
  have hQ1 : ∀ θ, ∑ x,Q θ x=1 := fun θ => prodMass_total (P θ) (hP1 θ)
  have hp0 (x : M.I → M.A) : 0 ≤ p x :=
    Finset.sum_nonneg fun θ _ => mul_nonneg (hw0 θ) (hQ0 θ x)
  have hp1 : ∑ x,p x=1 := by
    change ∑ x,∑ θ,w θ*Q θ x=1
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hQ1,mul_one,hw1]
  obtain ⟨cert,hcert,_,_⟩ := core_certificate_minimum M p d τ hp0 hp1 hτ hτ1
  let upper := {k | CoreCertificate M p d τ k}
  let lower := fun δ => {k | LiteralInformationRate p d δ k}
  have hsound : ∀ k ∈ upper, ObservationCostAt p d τ k :=
    fun _ hk => core_certificate_sound hk
  have hwyner : wynerLeafCharge p d τ ∈ upper :=
    CoreCertificate.wyner p d τ hp0 hp1 hτ hτ1
  have hI : ∀ δ k, 0 ≤ δ →
      (∀ m < k, (∑ j ∈ range m,fixedAssignmentLeakMax (j+1) w Q) <
        2*((∑ θ,w θ*u θ^2-(∑ θ,w θ*u θ)^2)-(Real.sqrt δ+Real.sqrt η)^2)) → k ∈ lower δ := by
    intro δ k _ hk
    exact LiteralInformationRate.witness w Q u f η k hw0 hw1 hQ0 hQ1 rfl hu0 hu1 hb hdeg hη hf hk
  obtain ⟨q,hq,hρ,hlo,hqc,hc,hcomp⟩ := slow_leak_catalogue_comparison d τ η hd hτ hτ1 hη
    w P hw0 hw1 hP0 hP1 u hu0 hu1 f hb hdeg hf γ hγ hgap
    cert upper lower hcert hsound hwyner hI
  obtain ⟨info,hi,hiq⟩ := literal_information_catalogue_maximum p d τ hτ.le q hq.1
    (∅ : Set ℕ) (by simp)
  have himax : IsGreatest {k | LiteralInformationRate p d τ k} info := by simpa using hi
  refine ⟨cert,q,info,hcert,hq,himax,hiq,hρ,hlo,hqc,hc,?_,?_⟩
  · intro K hK hprod
    apply hcomp K 1 info hK le_rfl hprod
    simpa [lower] using himax
  · intro K S hK hS hprod
    have hδ : 0 < τ/S := div_pos hτ (by linarith)
    have hδ1 : τ/S ≤ 1 := (div_le_iff₀ (by linarith : 0 < S)).mpr (by linarith)
    have hupper := slow_leak_polynomial_wyner_leaf p hp0 hp1 d hd (τ/S) hδ hδ1
    obtain ⟨i,hi,_⟩ := literal_information_catalogue_maximum p d (τ/S) hδ.le _ hupper
      (∅ : Set ℕ) (by simp)
    have hi' : IsGreatest {k | LiteralInformationRate p d (τ/S) k} i := by simpa using hi
    exact ⟨i,hi',hcomp K S i hK hS hprod hi'⟩

end
end Nightfall.GEv6
