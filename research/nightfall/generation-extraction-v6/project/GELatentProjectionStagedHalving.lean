import GELatentProjectionBlockAverage

namespace Nightfall.GEv6.LatentProjection
open Finset
noncomputable section

/-- A staged block of the indicated integer length halves its expected
posterior variance; the input bounds are on the joint level-history law. -/
theorem two_potential_stage_halving {J : Type} [Fintype J]
    (w v : J → ℝ) (energy : J → Bool) (p d a b J0 r start finish : ℝ) (m : ℕ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j,w j=1) (hv : ∀ j, 0 ≤ v j)
    (hp : 1 ≤ p) (hd : 0 ≤ d) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hm : 0 < m) (hs : start ≤ r)
    (hfinal : finish ≤ ∑ j,w j*v j)
    (he : d*r/(a*(r/4)^p) ≤ (m:ℝ))
    (hi : J0/(b*(r/4)^((3:ℝ))) ≤ (m:ℝ))
    (hA : (∑ j,w j * (if energy j then v j else 0)^p) ≤ d*start/(a*m))
    (hB : (∑ j,w j * (if energy j then 0 else v j)^((3:ℝ))) ≤ J0/(b*m)) :
    finish ≤ r/2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hE : d*start/(a*m) ≤ (r/4)^p := by
    apply (div_le_iff₀ (show 0 < a*(m:ℝ) by positivity)).2
    have t := (div_le_iff₀ (show 0 < a*(r/4)^p by positivity)).1 he
    calc
      d*start ≤ d*r := mul_le_mul_of_nonneg_left hs hd
      _ ≤ (m:ℝ)*(a*(r/4)^p) := t
      _ = _ := by ring
  have hI : J0/(b*m) ≤ (r/4)^((3:ℝ)) := by
    apply (div_le_iff₀ (show 0 < b*(m:ℝ) by positivity)).2
    have t := (div_le_iff₀ (show 0 < b*(r/4)^((3:ℝ)) by positivity)).1 hi
    exact t.trans_eq (by ring)
  have hh := two_potential_block_average w v energy p ((r/4)^p) ((r/4)^((3:ℝ)))
    finish hw hw1 hv hp hfinal (hA.trans hE) (hB.trans hI)
  have hp0 : (0:ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hr0 : 0 ≤ r/4 := by positivity
  rw [← Real.rpow_mul hr0, ← Real.rpow_mul hr0,
    show p*(1/p)=1 by field_simp,
    show (3:ℝ)*(1/3)=1 by norm_num, Real.rpow_one] at hh
  linarith

/-- A finite concatenation of halving stages reaches the dyadic target. -/
theorem staged_dyadic_variance (V : ℕ → ℝ) (step : ℕ → ℕ)
    (h0 : V 0 ≤ 1/4) (N : ℕ)
    (hh : ∀ j < N, V (∑ k ∈ range j, step k) ≤ (1/4:ℝ)/(2:ℝ)^j →
      V (∑ k ∈ range (j+1), step k) ≤ ((1/4:ℝ)/(2:ℝ)^j)/2) :
    V (∑ k ∈ range N, step k) ≤ (1/4:ℝ)/(2:ℝ)^N := by
  have aux : ∀ j ≤ N, V (∑ k ∈ range j, step k) ≤ (1/4:ℝ)/(2:ℝ)^j := by
    intro j
    induction j with
    | zero => intro _; simpa using h0
    | succ j ih =>
      intro hj
      have ht := hh j (by omega) (ih (by omega))
      rw [pow_succ, ← div_div]
      exact ht
  exact aux N le_rfl

end
end Nightfall.GEv6.LatentProjection
