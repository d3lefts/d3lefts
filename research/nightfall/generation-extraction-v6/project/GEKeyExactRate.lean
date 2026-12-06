import GEKeyAsymptotic

namespace Nightfall.GEv6.FullRank
open Filter Finset Nightfall.GEv6
noncomputable section

theorem alphabet_exp_bound_implies_log_bound (c : ℕ) (u : ℝ)
    (hc : (c : ℝ) ≤ (2:ℝ)^u) (hu : 0 ≤ u) :
    Real.log (c : ℝ) / Real.log 2 ≤ u := by
  by_cases hz : c = 0
  · simpa [hz] using hu
  have hc0 : 0 < (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have h := Real.strictMonoOn_log.monotoneOn
    (show (c : ℝ) ∈ Set.Ioi 0 from hc0)
    (show (2:ℝ)^u ∈ Set.Ioi 0 from Real.rpow_pos_of_pos (by norm_num) _) hc
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at h
  exact (div_le_iff₀ (Real.log_pos (by norm_num))).2 h

theorem normalized_finite_entropy_nonnegative {K : Type} [Fintype K] (p : K → ℝ)
    (h : ∀ k, 0 ≤ p k) (ht : ∑ k, p k = 1) : 0 ≤ entropy p := by
  classical
  have h₁ (k : K) : p k ≤ 1 := by
    rw [← ht]
    exact Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ k)
  unfold entropy
  apply Finset.sum_nonneg
  intro x _
  have hlog : Real.log (p x) ≤ 0 := Real.log_nonpos (h x) (h₁ x)
  first
  | exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (h x) hlog)
  | exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (h x)) hlog

theorem entropy_rate_eventual_of_liminf (H : ℕ → ℝ) (hH : ∀ n, 0 ≤ H n)
    (r : ℝ) (hr : 0 < r) (hl : r ≤ Filter.liminf (fun n : ℕ => H n / n) atTop) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*(r/2) ≤ H n := by
  have hu : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fun n : ℕ => H n / n) := by
    refine ⟨0,?_⟩
    exact Filter.eventually_map.2 (Filter.Eventually.of_forall (fun n =>
      div_nonneg (hH n) (Nat.cast_nonneg n)))
  have h : ∀ᶠ n : ℕ in atTop, r/2 < H n / n :=
    Filter.eventually_lt_of_lt_liminf ((show r/2 < r by linarith).trans_le hl) hu
  filter_upwards [h, eventually_ge_atTop (1:ℕ)] with n hn hn1
  have hpos : (0:ℝ) < n := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hh := (lt_div_iff₀ hpos).mp hn
  simpa [mul_comm] using hh.le

end
end Nightfall.GEv6.FullRank
