import GERankBallCount

/-! A direct finite certificate for the strengthened depth lower bound.
For 0 < x ≤ 1, multiply the truncated binomial sum by x^t and bound
it by (1+x)^n. Choose x = (2/3)^L/L. The resulting finite inequality
implies the desired asymptotic constant without a t ≤ n/2 split. -/
namespace Nightfall.GEv6.RankBallCount
open Finset Real
open Classical
noncomputable section

theorem truncated_binomial_tilt (n t : ℕ) (x : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) :
    x^t * (∑ j ∈ range (t+1), (n.choose j : ℝ)) ≤ (1+x)^n := by
  have hpow (j : ℕ) (hj : j ≤ t) : x^t ≤ x^j := by
    have he : t=j+(t-j) := by omega
    rw [he,pow_add]
    have hsmall : x^(t-j) ≤ 1 := pow_le_one₀ hx.le hx1
    nlinarith [pow_nonneg hx.le j]
  have h₁ : x^t * (∑ j ∈ range (t+1), (n.choose j : ℝ)) ≤
      ∑ j ∈ range (t+1), x^j*(n.choose j : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (hpow j (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)
  have h₂ : (∑ j ∈ range (t+1), x^j*(n.choose j : ℝ)) ≤
      ∑ j ∈ range (n+1), x^j*(n.choose j : ℝ) := by
    by_cases ht : t ≤ n
    · have hsub : range (t+1) ⊆ range (n+1) := by
        intro j hj
        exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) (Nat.succ_le_succ ht))
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    · have hsub : range (n+1) ⊆ range (t+1) := by
        intro j hj
        exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) (Nat.succ_le_succ (le_of_lt (lt_of_not_ge ht))))
      apply le_of_eq
      symm
      apply Finset.sum_subset hsub
      intro j hj hjn
      have hj' : n < j := by
        have hn := mt mem_range.mpr hjn
        omega
      rw [Nat.choose_eq_zero_of_lt hj',Nat.cast_zero,mul_zero]
  calc
    _ ≤ _ := h₁
    _ ≤ _ := h₂
    _ = (1+x)^n := by
      rw [add_comm (1:ℝ) x,add_pow]
      simp

/-- An exact finite inequality for any positive lower bound on the fraction
of states covered. The right-hand side is independent of a rank-ball model
except for its certified binomial upper bound. -/
theorem depth_log_lower (n t : ℕ) (M b c x : ℝ)
    (hM : 0 < M) (hc : 0 < c) (hb : c*M ≤ b)
    (hcount : b ≤ ∑ j ∈ range (t+1), (n.choose j : ℝ))
    (hx : 0 < x) (hx1 : x ≤ 1) :
    Real.log c + Real.log M ≤ (n:ℝ)*x - (t:ℝ)*Real.log x := by
  have htilt := truncated_binomial_tilt n t x hx hx1
  have hp : 0 < x^t*(c*M) := mul_pos (pow_pos hx _) (mul_pos hc hM)
  have hle : x^t*(c*M) ≤ (1+x)^n :=
    (mul_le_mul_of_nonneg_left (hb.trans hcount) (pow_nonneg hx.le _)).trans htilt
  have hlog := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr hp)
    (Set.mem_Ioi.mpr (hp.trans_le hle)) hle
  rw [Real.log_mul (pow_ne_zero _ hx.ne') (mul_ne_zero hc.ne' hM.ne'),
    Real.log_mul hc.ne' hM.ne',Real.log_pow,Real.log_pow] at hlog
  have hln : Real.log (1+x) ≤ x := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+x by linarith)
    linarith
  have hh := mul_le_mul_of_nonneg_left hln (show 0 ≤ (n:ℝ) by positivity)
  linarith

/-- At tensor depth L ≥ 1, take x=(2/3)^L/L. Any fraction-c coverage
forces this finite lower bound, including the exact log(3/2) constant. -/
theorem tensor_depth_finite (L t : ℕ) (hL : 1 ≤ L) (b c : ℝ)
    (hc : 0 < c) (hb : c*(2:ℝ)^((2:ℕ)^L) ≤ b)
    (hcount : b ≤ ∑ j ∈ range (t+1), ((3^L : ℕ).choose j : ℝ)) :
    (2:ℝ)^L * Real.log 2 + Real.log c ≤
      (2:ℝ)^L/(L:ℝ) + (t:ℝ)*((L:ℝ)*Real.log (3/2) + Real.log (L:ℝ)) := by
  have hL0 : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL1 : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  let x := (2/3:ℝ)^L/(L:ℝ)
  have hx : 0 < x := div_pos (pow_pos (by norm_num) _) hL0
  have hx1 : x ≤ 1 := by
    apply (div_le_iff₀ hL0).2
    rw [one_mul]
    exact (pow_le_one₀ (by norm_num : 0 ≤ (2/3:ℝ)) (by norm_num)).trans hL1
  have hh := depth_log_lower (3^L) t ((2:ℝ)^((2:ℕ)^L)) b c x
    (pow_pos (by norm_num) _) hc hb hcount hx hx1
  rw [Real.log_pow] at hh
  push_cast at hh
  have hmul : (3:ℝ)^L*x = (2:ℝ)^L/(L:ℝ) := by
    dsimp [x]
    rw [← mul_div_assoc,← mul_pow]
    norm_num
  have hlog : Real.log x = -((L:ℝ)*Real.log (3/2)+Real.log (L:ℝ)) := by
    dsimp [x]
    rw [Real.log_div (pow_ne_zero _ (by norm_num)) hL0.ne',Real.log_pow]
    have he : Real.log (2/3:ℝ) = -Real.log (3/2:ℝ) := by
      rw [Real.log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
        Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
      ring
    rw [he]
    ring
  rw [hmul,hlog] at hh
  linarith

end
end Nightfall.GEv6.RankBallCount
