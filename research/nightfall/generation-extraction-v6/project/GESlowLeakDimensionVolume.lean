import Mathlib

namespace Nightfall.GEv6
open Finset
noncomputable section

/-- The Hamming-ball step in Lemma D, with integer powers only. The
one-quarter ball occupies at most 2^(-N/6) of the Boolean cube. -/
theorem quarter_hamming_ball_volume {X : Type} [DecidableEq X] (s : Finset X) :
    ((Finset.card (Finset.filter (fun t : Finset X => (4:ℕ) * Finset.card t ≤ Finset.card s) s.powerset) : ℝ)^12) ≤ (2:ℝ)^(10*s.card) := by
  let N := s.card
  let r := N/4
  let B := s.powerset.filter fun t : Finset X => 4*t.card≤N
  have hsub : B ⊆ s.powerset := fun t ht => (mem_filter.mp ht).1
  have he :
      (∑ t ∈ s.powerset,(1/3:ℝ)^t.card) = (4/3:ℝ)^N := by
    have h := Finset.sum_pow_mul_eq_add_pow (1/3:ℝ) 1 s
    rw [show (1/3:ℝ)+1=4/3 by norm_num] at h
    simpa only [one_pow,mul_one] using h
  have hsmall : (B.card:ℝ)*(1/3:ℝ)^r ≤ (4/3:ℝ)^N := calc
    _ = ∑ _t ∈ B,(1/3:ℝ)^r := by simp
    _ ≤ ∑ t ∈ B,(1/3:ℝ)^t.card := by
      apply sum_le_sum
      intro t ht
      have ht' : 4*t.card≤N := (mem_filter.mp ht).2
      have hr : t.card ≤ r := by dsimp [r]; omega
      have ha : (1/3:ℝ)^(r-t.card) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [show r = t.card + (r-t.card) by omega, pow_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (1/3:ℝ)^t.card)
    _ ≤ ∑ t ∈ s.powerset,(1/3:ℝ)^t.card :=
      sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => by positivity)
    _ = _ := he
  have hinv : (1/3:ℝ)^r = ((3:ℝ)⁻¹)^r := by norm_num
  have hB : (B.card:ℝ) ≤ (4/3:ℝ)^N*3^r := by
    rw [hinv,inv_pow,← div_eq_mul_inv] at hsmall
    exact (div_le_iff₀ (by positivity)).mp hsmall
  have hN : 12*r ≤ 3*N := by dsimp [r]; omega
  change (B.card:ℝ)^12 ≤ (2:ℝ)^(10*N)
  calc
    _ ≤ ((4/3:ℝ)^N*3^r)^12 := pow_le_pow_left₀ (by positivity) hB _
    _ = ((4/3:ℝ)^12)^N*(3:ℝ)^(r*12) := by
      rw [mul_pow, ← pow_mul (4/3:ℝ) N 12, ← pow_mul (4/3:ℝ) 12 N,
        ← pow_mul (3:ℝ) r 12, Nat.mul_comm N 12]
    _ ≤ ((4/3:ℝ)^12)^N*(3:ℝ)^(3*N) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (((4/3:ℝ)^12)*(3:ℝ)^3)^N := by simp only [mul_pow,pow_mul]
    _ ≤ ((2:ℝ)^10)^N := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := (pow_mul _ _ _).symm

/-- Membership presentation avoids a choice of decidability for the filter. -/
theorem quarter_hamming_ball_volume_of_membership {X : Type} [DecidableEq X]
    (s : Finset X) (B : Finset (Finset X))
    (hB : ∀ t : Finset X, t ∈ B ↔ t ⊆ s ∧ (4:ℕ) * Finset.card t ≤ Finset.card s) :
    (B.card:ℝ)^12 ≤ (2:ℝ)^(10*s.card) := by
  have he : B = s.powerset.filter (fun t : Finset X => (4:ℕ) * Finset.card t ≤ Finset.card s) := by
    ext t
    rw [hB,mem_filter,mem_powerset]
  rw [he]
  exact quarter_hamming_ball_volume s

end
end Nightfall.GEv6
