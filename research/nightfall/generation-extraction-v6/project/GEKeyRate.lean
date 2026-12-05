import GEFixedPartitionOptimum
import GEVanishingKeyEvent

namespace Nightfall.GEv6.FullRank
open Finset Real Nightfall.GEv6 Nightfall.GEv6.ParallelOptimum

variable {K : Type} [Fintype K] [DecidableEq K]

theorem key_entropy_le_log_card (p : K → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) :
    entropy p ≤ Real.log (Fintype.card K : ℝ) := by
  have hs : 0 < (univ.filter (fun x => 0 < p x)).card := by
    by_contra! hz
    have hn (x : K) : p x = 0 := by
      apply le_antisymm _ (hp x)
      by_contra! hx
      exact (not_lt_of_ge hz) (Finset.card_pos.mpr ⟨x, by simp [hx]⟩)
    simp [hn] at ht
  have hc : (univ.filter (fun x => 0 < p x)).card ≤ Fintype.card K := by
    simpa using card_filter_le (s := (univ : Finset K)) (fun x => 0 < p x)
  exact (entropy_support_le p hp ht).trans
    (Real.log_le_log (by exact_mod_cast hs) (by exact_mod_cast hc))

/-- Separate one atom from its complement, including the mass-one boundary. -/
theorem entropy_single_key_bound (p : K → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (a : K) :
    entropy p ≤ Real.log 2 + (1-p a) * Real.log (Fintype.card K : ℝ) := by
  let c : K → Bool := fun x => decide (x = a)
  have htrue : sliceMass c p true = p a := by simp [sliceMass,c]
  have htot : ∑ b, sliceMass c p b = 1 := (slice_mass_total c p).trans ht
  have hfalse : sliceMass c p false = 1 - p a := by
    rw [Fintype.sum_bool, htrue] at htot
    linarith
  have hbit : entropy (sliceMass c p) ≤ Real.log 2 := by
    simpa using key_entropy_le_log_card _ (slice_nonneg c p hp) htot
  have hterm : sliceMass c p true * entropy (conditionalMass c p true) = 0 := by
    by_cases hz : p a = 0
    · simp [htrue,hz]
    · have hpnt : entropy (conditionalMass c p true) = 0 := by
        unfold entropy conditionalMass
        simp only [c, decide_eq_true_eq, htrue]
        apply Finset.sum_eq_zero
        intro x _
        by_cases h : x = a
        · subst x
          simp [hz, Real.negMulLog]
        · simp [h, Real.negMulLog]
      rw [hpnt,mul_zero]
  have hrest : sliceMass c p false * entropy (conditionalMass c p false) ≤
      sliceMass c p false * Real.log (Fintype.card K : ℝ) := by
    by_cases hz : sliceMass c p false = 0
    · simp [hz]
    · apply mul_le_mul_of_nonneg_left _ (slice_nonneg c p hp false)
      apply key_entropy_le_log_card _ _ (conditional_total c p false hz)
      intro x
      unfold conditionalMass
      apply div_nonneg _ (slice_nonneg c p hp false)
      split <;> simp_all
  rw [entropy_coarsening c p hp, Fintype.sum_bool, hterm, zero_add]
  exact add_le_add hbit (by simpa only [hfalse] using hrest)

theorem positive_key_rate_mass_gap (p : K → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (a : K)
    (n r b s : ℝ) (hn : 0 < n) (hb : 0 < b)
    (hsize : Real.log (Fintype.card K : ℝ) / Real.log 2 ≤ b*n)
    (hrate : n*r - s ≤ entropy p / Real.log 2)
    (hsmall : s+1 ≤ n*r/2) :
    r/(2*b) ≤ 1-p a := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 ≤ 1-p a := by
    have hh := Finset.single_le_sum (fun k (_ : k ∈ univ) => hp k) (mem_univ a)
    linarith
  have h := (div_le_div_of_nonneg_right (entropy_single_key_bound p hp ht a) hl.le)
  rw [add_div, div_self hl.ne', mul_div_assoc] at h
  have hcap := mul_le_mul_of_nonneg_left hsize h1
  apply (div_le_iff₀ (by positivity : 0 < 2*b)).2
  have ht : n*r ≤ n*((1-p a)*(2*b)) := by
    nlinarith only [hrate,h,hcap,hsmall]
  exact le_of_mul_le_mul_left ht hn

end Nightfall.GEv6.FullRank
