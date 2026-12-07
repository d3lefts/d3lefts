import GETranscriptExactLedger
import GEExtraction

namespace Nightfall.GEv6
open Finset
noncomputable section

/-- The lower-bound part of the slow-leak argument uses the actual terminal
read transcript and the exact paid-depth information ledger. A supplied
hereditary cap on each paid-depth term yields the printed rate bound. -/
theorem slow_leak_actual_tree_lower {X T I B : Type}
    [Fintype X] [Fintype T] [Fintype B] [DecidableEq I] [DecidableEq B]
    (obs : I → X → B) (r : ReadTree I B) (n : ℕ)
    (w : T → ℝ) (Q : T → X → ℝ)
    (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hQ0 : ∀ t x, 0 ≤ Q t x) (hQ1 : ∀ t, ∑ x, Q t x = 1) (hfit : Fits n r)
    (u : T → ℝ) (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1)
    (est : ↥(possibleReadTranscripts r) → ℝ) (ρ γ : ℝ)
    (hρ : 0 ≤ ρ) (hγ : 0 < γ)
    (hcap : ∀ k ∈ range n, gainAtDepth obs k w Q r ≤ ρ)
    (hmse : (∑ t, ∑ x, w t * Q t x * (u t - est (treeTranscript obs r x)) ^ 2) ≤
      (∑ t, w t * u t ^ 2 - (∑ t, w t * u t) ^ 2) - γ) :
    0 < ρ ∧ 2 * γ / ρ ≤ (n : ℝ) := by
  classical
  have hl := Extraction.extraction_requirement (treeTranscript obs r) w Q
    hw0 hw1 hQ0 hQ1 u hu0 hu1 est
  change _ - terminalTranscriptInfo obs r w Q / 2 ≤ _ at hl
  have hi : 2 * γ ≤ terminalTranscriptInfo obs r w Q := by linarith
  have hsum : (∑ k ∈ range n, gainAtDepth obs k w Q r) ≤ (n : ℝ) * ρ := by
    calc
      _ ≤ ∑ _k ∈ range n, ρ := Finset.sum_le_sum hcap
      _ = _ := by simp [nsmul_eq_mul]
  rw [← exact_literal_paid_read_ledger obs r n w Q hw0 hw1 hQ0 hQ1 hfit] at hsum
  have hpos : 0 < ρ := by
    by_contra! hz
    have hz0 := le_antisymm hz hρ
    rw [hz0, mul_zero] at hsum
    linarith
  exact ⟨hpos, (div_le_iff₀ hpos).mpr (hi.trans hsum)⟩

/-- The last comparison in §7.3, once the depth-certificate and
the information-witness admission rules are instantiated. -/
theorem slow_leak_certificate_comparison (A P J γ ρ cert info : ℝ)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hinfo : 0 ≤ info) (hr : 0 < ρ)
    (hJ : J * ρ ≤ P * γ) (hcert : cert ≤ A * (1+J)+1)
    (hwitness : 2 * γ / ρ - 1 ≤ info) :
    cert ≤ (A+1)*(1+P)*(1+info) := by
  have hj : J ≤ P * (γ/ρ) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hr).2 hJ
  have hγ : γ/ρ ≤ (1+info)/2 := by
    rw [mul_div_assoc] at hwitness
    linarith
  have hm := mul_le_mul_of_nonneg_left hγ hP
  calc
    cert ≤ A * (1+J)+1 := hcert
    _ ≤ A * (1+P*((1+info)/2))+1 := by
      have hh := add_le_add_right (mul_le_mul_of_nonneg_left
        (add_le_add_left (hj.trans hm) 1) hA) 1
      convert hh using 1 <;> ring
    _ ≤ (A+1)*(1+P)*(1+info) := by
      have hp := mul_nonneg (mul_nonneg hA hP) (show 0 ≤ 1+info by linarith)
      nlinarith [mul_nonneg hP hinfo, mul_nonneg hA hinfo]

end
end Nightfall.GEv6
