import ProductRowBound

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype T]

/-- For a fixed seed, averaging the squared response to label-specific rare
switches costs at most the fractional row bound times their coordinatewise
probability cap. The switched coordinates need not be independent. -/
theorem weighted_rare_switch_energy
    (g : (I → A) → ℝ) (d : ℕ) (hg : HasProdDegreeLE g d)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (x : I → A) (y : T → I → A) (π : T → ℝ) (hπ : ∀ θ, 0 ≤ π θ)
    (S : T → Finset I) (hS : ∀ θ i, i ∉ S θ → y θ i = x i)
    (w : ℝ) (hw : 0 ≤ w)
    (hrare : ∀ i, ∑ θ ∈ univ.filter (fun θ => i ∈ S θ), π θ ≤ w) :
    (∑ θ, π θ*(g x-g (y θ))^2) ≤ Real.pi^2*(d:ℝ)^2*w := by
  classical
  have ha (z : I → A) : |g z| ≤ 1 := by
    rw [abs_of_nonneg (hb z).1]
    exact (hb z).2
  obtain ⟨a,ha0,hcost,hcover⟩ := product_row_bound d g ha hg x
  have hsingle (θ : T) : (g x-g (y θ))^2 ≤ ∑ i ∈ S θ, a i := by
    have hs : disagree x (y θ) ⊆ S θ := by
      intro i hi
      by_contra h
      exact (mem_disagree x (y θ) i).mp hi ((hS θ i h).symm)
    have hsup : |g x - g (y θ)| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hb x).1,(hb (y θ)).2], by linarith [(hb x).2,(hb (y θ)).1]⟩
    calc
      (g x-g (y θ))^2 = |g x-g (y θ)| * |g x-g (y θ)| := by
        rw [← pow_two, sq_abs]
      _ ≤ |g x-g (y θ)| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hsup (abs_nonneg _)
      _ ≤ ∑ i ∈ disagree x (y θ), a i := hcover (y θ)
      _ ≤ ∑ i ∈ S θ, a i := Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => ha0 i)
  calc
    _ ≤ ∑ θ, π θ * (∑ i ∈ S θ, a i) :=
      Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hsingle θ) (hπ θ)
    _ = ∑ i, a i * (∑ θ ∈ univ.filter (fun θ => i ∈ S θ), π θ) := by
      have hf (θ : T) : (univ : Finset I).filter (fun i => i ∈ S θ) = S θ := by
        ext; simp
      have he (θ : T) : (∑ i ∈ S θ, a i) = ∑ i, if i ∈ S θ then a i else 0 := by
        rw [← Finset.sum_filter, hf θ]
      simp only [he, Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun θ _ => by
          by_cases h : i ∈ S θ <;> simp [h,mul_comm]
    _ ≤ ∑ i, a i*w :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrare i) (ha0 i)
    _ = (∑ i, a i)*w := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hcost hw

end
end Nightfall.GEv6.LatentProjection
