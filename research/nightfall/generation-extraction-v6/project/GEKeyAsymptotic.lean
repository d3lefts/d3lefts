import GEKeyJointLaw

namespace Nightfall.GEv6.FullRank
open Filter Finset Nightfall.GEv6

/-- The classical limit step of Proposition 6.3 for varying finite alphabets.
The entropy-rate lower bound is any eventual positive floor; the only
remaining quantum input is the common subunit cap for all event tests. -/
theorem no_vanishing_error_with_event_cap
    (K : ℕ → Type) [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    (q : ∀ n, K n × K n → ℝ)
    (hq : ∀ n z, 0 ≤ q n z) (ht : ∀ n, ∑ z, q n z = 1)
    (r b m : ℝ) (hr : 0 < r) (hb : 0 < b) (hm : m < 1)
    (hsize : ∀ᶠ n : ℕ in atTop, Real.log (Fintype.card (K n) : ℝ) / Real.log 2 ≤ b*n)
    (hrate : ∀ᶠ n : ℕ in atTop, (n : ℝ)*r ≤ entropy (leftKeyLaw (q n)) / Real.log 2)
    (hc : ∀ᶠ n : ℕ in atTop, ∀ S : Finset (K n),
      let T := keyEventOfLaw (q n) (hq n) (ht n) S
      T.covariance ≤ m * Real.sqrt (T.left*(1-T.left) * (T.right*(1-T.right)))) :
    ¬ Tendsto (fun n => keyMismatch (q n)) atTop (nhds 0) := by
  let γ := min (1/3 : ℝ) (r/(2*b))
  let d := min (γ/2) ((1-m)*γ*(1-γ))
  have hg : 0 < γ := lt_min (by norm_num) (by positivity)
  have hg3 : γ ≤ 1/3 := min_le_left _ _
  have hd : 0 < d := lt_min (by positivity)
    (mul_pos (mul_pos (by linarith) hg) (by linarith))
  have hlarge : ∀ᶠ n : ℕ in atTop, 0 < n ∧ (1:ℝ) ≤ n*r/2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2/r)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hNn : N ≤ n := (le_max_left _ _).trans hn
    have hnr : 2/r < (n:ℝ) := hN.trans_le (by exact_mod_cast hNn)
    have hmul := (div_lt_iff₀ hr).mp hnr
    exact ⟨by omega, by linarith⟩
  have hfloor : ∀ᶠ n : ℕ in atTop, d ≤ keyMismatch (q n) := by
    filter_upwards [hsize, hrate, hc, hlarge] with n hs hrt hcor hbig
    have hpos : (0:ℝ) < n := by exact_mod_cast hbig.1
    have hsmall : (0:ℝ)+1 ≤ n*r/2 := by simpa using hbig.2
    have hr' : (n:ℝ)*r-0 ≤ entropy (leftKeyLaw (q n)) / Real.log 2 := by
      simpa using hrt
    exact positive_rate_joint_key_mismatch (q n) (hq n) (ht n)
      n r b 0 m hpos hr hb hm hs hr' hsmall hcor
  intro hlim
  have hless : ∀ᶠ n : ℕ in atTop, keyMismatch (q n) < d :=
    (tendsto_order.1 hlim).2 d hd
  have hbad : ∀ᶠ _n : ℕ in atTop, False := by
    filter_upwards [hfloor,hless] with n h₁ h₂
    exact (not_lt_of_ge h₁) h₂
  exact hbad.exists.elim (fun _ h => h)

end Nightfall.GEv6.FullRank
