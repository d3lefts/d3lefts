import GELatentProjectionStagedHalving

namespace Nightfall.GEv6.LatentProjection
open Finset
noncomputable section

theorem geometric_growth_budget (z : ℝ) (hz : 1 < z) (N : ℕ) :
    (∑ j ∈ range (N+1), z^j) ≤ z^N/(1-1/z) := by
  have hz0 : 0 < z := by linarith
  have hd : 0 < z-1 := sub_pos.mpr hz
  have hsum : ∀ n : ℕ, (∑ j ∈ range n, z^j) * (z-1) = z^n-1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,ih,pow_succ]
      ring
  have h : (∑ j ∈ range (N+1), z^j) ≤ z^(N+1)/(z-1) :=
    (le_div_iff₀ hd).2 (by rw [hsum]; linarith)
  refine h.trans_eq ?_
  have hnon : 1-1/z ≠ 0 := by
    intro hh
    have he : (1:ℝ)/z = 1 := by linarith
    have := (div_eq_iff hz0.ne').1 he
    linarith
  rw [pow_succ]
  field_simp [hz0.ne',hd.ne',hnon]
  <;> ring

/-- Charge an integer length for each stage, with no rounding hidden in
the geometric sums. The last-stage caps can be instantiated at the
requested tolerance. -/
theorem rounded_two_potential_schedule_budget (a b E L Emax Lmax : ℝ) (N : ℕ)
    (ha : 1 < a) (hb : 1 < b) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (hEmax : E*a^N ≤ Emax) (hLmax : L*b^N ≤ Lmax) :
    ((∑ j ∈ range (N+1), ⌈max 1 (max (E*a^j) (L*b^j))⌉₊ : ℕ):ℝ) ≤
      2*((N:ℝ)+1) + Emax/(1-1/a) + Lmax/(1-1/b) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hap : 0 < 1-1/a := sub_pos.mpr ((div_lt_iff₀ ha0).2 (by linarith))
  have hbp : 0 < 1-1/b := sub_pos.mpr ((div_lt_iff₀ hb0).2 (by linarith))
  have hstep (j : ℕ) : (⌈max 1 (max (E*a^j) (L*b^j))⌉₊:ℝ) ≤ 2+E*a^j+L*b^j := by
    have he : 0 ≤ E*a^j := by positivity
    have hl : 0 ≤ L*b^j := by positivity
    have hm : 0 ≤ max 1 (max (E*a^j) (L*b^j)) :=
      (show (0:ℝ) ≤ 1 by norm_num).trans (le_max_left _ _)
    have hmax : max 1 (max (E*a^j) (L*b^j)) ≤ 1+E*a^j+L*b^j := by
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    have hh := (Nat.ceil_lt_add_one hm).le
    linarith
  have hEtotal : (∑ j ∈ range (N+1), E*a^j) ≤ Emax/(1-1/a) := by
    rw [← Finset.mul_sum]
    calc
      _ ≤ E*(a^N/(1-1/a)) := mul_le_mul_of_nonneg_left (geometric_growth_budget a ha N) hE
      _ = E*a^N/(1-1/a) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hEmax hap.le
  have hLtotal : (∑ j ∈ range (N+1), L*b^j) ≤ Lmax/(1-1/b) := by
    rw [← Finset.mul_sum]
    calc
      _ ≤ L*(b^N/(1-1/b)) := mul_le_mul_of_nonneg_left (geometric_growth_budget b hb N) hL
      _ = L*b^N/(1-1/b) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hLmax hbp.le
  push_cast
  apply (Finset.sum_le_sum (fun j _ => hstep j)).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have hconst : (∑ _j ∈ range (N+1), (2:ℝ)) = 2*((N:ℝ)+1) := by simp [nsmul_eq_mul,mul_comm]
  rw [hconst]
  linarith

end
end Nightfall.GEv6.LatentProjection
