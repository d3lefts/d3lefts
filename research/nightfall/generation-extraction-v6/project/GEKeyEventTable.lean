import GEVanishingKeyEvent

namespace Nightfall.GEv6.FullRank

/-- The 2×2 outcome table of a publicly fixed test on both keys. -/
structure KeyEventTable where
  yesYes : ℝ
  yesNo : ℝ
  noYes : ℝ
  noNo : ℝ
  yesNo_nonneg : 0 ≤ yesNo
  noYes_nonneg : 0 ≤ noYes
  normalized : yesYes + yesNo + noYes + noNo = 1

namespace KeyEventTable

def left (T : KeyEventTable) : ℝ := T.yesYes + T.yesNo
def right (T : KeyEventTable) : ℝ := T.yesYes + T.noYes
def mismatch (T : KeyEventTable) : ℝ := T.yesNo + T.noYes
def covariance (T : KeyEventTable) : ℝ := T.yesYes - T.left * T.right

theorem marginal_gap_le_mismatch (T : KeyEventTable) :
    |T.right - T.left| ≤ T.mismatch := by
  apply abs_le.mpr
  unfold left right mismatch
  constructor <;> linarith [T.yesNo_nonneg, T.noYes_nonneg]

theorem covariance_eq_variance_sub_mismatch (T : KeyEventTable) :
    T.covariance =
      (T.left*(1-T.left) + T.right*(1-T.right) -
        (T.mismatch - (T.left-T.right)^2)) / 2 := by
  unfold covariance left right mismatch
  ring

theorem forces_error (T : KeyEventTable) (γ r : ℝ)
    (hg : 0 < γ) (hg3 : γ ≤ 1/3)
    (hl : γ ≤ T.left) (hL : T.left ≤ 1-γ) (hr : r < 1)
    (hc : T.covariance ≤ r * Real.sqrt (T.left*(1-T.left) * (T.right*(1-T.right)))) :
    min (γ/2) ((1-r)*γ*(1-γ)) ≤ T.mismatch := by
  apply balanced_event_forces_error T.left T.right T.mismatch γ r hg hg3 hl hL
    (add_nonneg T.yesNo_nonneg T.noYes_nonneg) T.marginal_gap_le_mismatch hr
  rw [← T.covariance_eq_variance_sub_mismatch]
  exact hc

end KeyEventTable

end Nightfall.GEv6.FullRank
