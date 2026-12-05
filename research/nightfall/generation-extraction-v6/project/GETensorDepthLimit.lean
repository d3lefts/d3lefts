import GERankBallDepth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Nightfall.GEv6.RankBallCount
open Finset Real Filter
open scoped Topology

/-- The liminf lower bound in its eventual form, including sequences
whose normalized depths tend to positive infinity. -/
theorem tensor_depth_eventually (t : ℕ → ℕ) (b : ℕ → ℝ) (c : ℝ)
    (hc : 0 < c)
    (hcover : ∀ᶠ L in atTop, c * (2:ℝ)^((2:ℕ)^L) ≤ b L)
    (hcount : ∀ᶠ L in atTop, b L ≤ ∑ j ∈ range (t L + 1), ((3^L : ℕ).choose j : ℝ))
    (q : ℝ) (hq : q < log 2 / log (3/2)) :
    ∀ᶠ L in atTop, q < (t L : ℝ) * L / (2:ℝ)^L := by
  have hlog : Tendsto (fun L : ℕ => log (L : ℝ) / L) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun L : ℕ => log c / (2:ℝ)^L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hinv : Tendsto (fun L : ℕ => 1 / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have ha : 0 < log (3/2 : ℝ) := Real.log_pos (by norm_num)
  have hf : Tendsto (fun L : ℕ =>
      (log 2 + log c / (2:ℝ)^L - 1/(L:ℝ)) / (log (3/2) + log (L:ℝ)/L))
      atTop (𝓝 (log 2 / log (3/2))) := by
    simpa only [Pi.div_def, Pi.add_def, Pi.sub_def, add_zero, sub_zero] using ((((show Tendsto (fun _ : ℕ => log 2) atTop (𝓝 (log 2)) from tendsto_const_nhds).add hpow).sub hinv).div
      (tendsto_const_nhds.add hlog) (show log (3/2:ℝ) + 0 ≠ 0 by simpa using ha.ne'))
  filter_upwards [hf.eventually (lt_mem_nhds hq), hcover, hcount, eventually_ge_atTop 1] with L hqL hb hcnt hL
  have hL1 : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hL0 : 0 < (L:ℝ) := by linarith
  have hP : 0 < (2:ℝ)^L := by positivity
  have hden : 0 < log (3/2:ℝ) + log (L:ℝ)/L :=
    add_pos_of_pos_of_nonneg ha (div_nonneg (log_nonneg hL1) hL0.le)
  apply hqL.trans_le
  apply (div_le_iff₀ hden).mpr
  have hfinite := tensor_depth_finite L (t L) hL (b L) c hc hb hcnt
  field_simp [hP.ne', hL0.ne'] at hfinite ⊢
  nlinarith only [hfinite]

end Nightfall.GEv6.RankBallCount
