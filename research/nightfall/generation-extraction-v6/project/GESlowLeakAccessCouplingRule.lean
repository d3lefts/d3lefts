import GESlowLeakObservationCost
import Route1AccessCoupling

namespace Nightfall.GEv6
open Finset Nightfall.Route1AccessCoupling Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Influence
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nonempty A]

/-- L8 admits arbitrary finite correlated noise. The mismatch budget is the
reference average of a conditional per-coordinate cap, not a uniform cap. -/
theorem access_coupling_observation_rule (p q : (I → A) → ℝ)
    (hq : ∀ y,0≤q y) (hq1 : ∑ y,q y=1)
    (C : (I → A) → (I → A) → ℝ) (hc : ∀ y x,0≤C y x)
    (hc1 : ∀ y,∑ x,C y x=1) (hmarg : ∀ x,p x=∑ y,q y*C y x)
    (η : (I → A) → ℝ) (hη0 : ∀ y,0≤η y)
    (hη : ∀ y i,(∑ x,C y x*miss y x i)≤η y)
    (d n : ℕ) (hd : 1≤d) (e u δ : ℝ) (he : 0≤e) (hu : 0<u)
    (clean : ∀ f : (I → A) → ℝ, (∀ x,0≤f x ∧ f x≤1) → HasProdDegreeLE f d →
      ∃ t : DTree I A, (∀ y,t.queries y≤n) ∧ (∑ y,q y*fail f t e y)≤δ) :
    ObservationCostAt p d ((e+u)^2+δ+((n:ℝ)+budgetK d/u)*(∑ y,q y*η y)) n := by
  intro f hf hdeg
  obtain ⟨t,ht,htail⟩ := clean f hf hdeg
  obtain ⟨a,ha,hrow⟩ := hasRows_of_degree f d hf hdeg
  have hp (x : I → A) : 0≤p x := by
    rw [hmarg]
    exact sum_nonneg fun y _ => mul_nonneg (hq y) (hc y x)
  have hpc : ∑ x,p x=∑ y,q y := by
    simp_rw [hmarg]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hc1,mul_one]
  have htrans := transfer_access_risk q p hq C hc hc1 hmarg f t a ha
    (fun y _ => η y) hη e u hu
  have hpath (y : I → A) : (∑ i ∈ touched t y,η y) ≤ (n:ℝ)*η y := by
    rw [Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hη0 y)
    exact_mod_cast (touched_card_le t y).trans (ht y)
  have hrows (y : I → A) : (∑ i,a y i*η y)/u ≤ budgetK d*η y/u := by
    rw [← Finset.sum_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hrow y) (hη0 y)) hu.le
  have htail' : (∑ x,p x*fail f t (e+u) x) ≤
      δ+((n:ℝ)+budgetK d/u)*(∑ y,q y*η y) := htrans.trans (by
    calc
      _ ≤ ∑ y,q y*(fail f t e y + ((n:ℝ)+budgetK d/u)*η y) := by
        apply sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (hq y)
        have hh := hrows y
        rw [show budgetK d*η y/u = (budgetK d/u)*η y by ring] at hh
        linarith [hpath y]
      _ = (∑ y,q y*fail f t e y)+((n:ℝ)+budgetK d/u)*(∑ y,q y*η y) := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ ≤ _ := add_le_add htail le_rfl)
  refine ⟨generalBoundedClip n t,general_bounded_clip_fits n t,?_⟩
  rw [treeLoss_eq_original_mse]
  simp_rw [fun x => general_bounded_clip_eval t x n (ht x)]
  calc
    _ ≤ ∑ x,p x*((e+u)^2+fail f t (e+u) x) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hp x)
      exact Mix.clipped_squared_loss_le _ _ _ (hf x).1 (hf x).2 (add_nonneg he hu.le)
    _ = (∑ x,p x)*(e+u)^2+(∑ x,p x*fail f t (e+u) x) := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    _ ≤ _ := by
      -- The word "law" supplies normalization of the reference. Without
      -- normalization the appropriate factor is its total mass.
      rw [hpc, hq1, one_mul]
      linarith
end
end Nightfall.GEv6
