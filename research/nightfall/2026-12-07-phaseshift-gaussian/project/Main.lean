import Mathlib

namespace Nightfall.PhaseshiftGaussian

/-- Growth exponent of the Gaussian transform with variance U/100. -/
noncomputable def rate (theta beta gamma t : ℝ) : ℝ :=
  beta - theta + ((beta - theta)^2 - (gamma - t)^2) / 200

/-- All unmodulated modes are bounded by the upper envelope at B and d. -/
theorem unmodulated_bound (theta beta B gamma d : ℝ)
    (ht : theta ≤ 1) (hb : 0 ≤ beta) (hB : beta ≤ B)
    (hd : d^2 ≤ gamma^2) :
    rate theta beta gamma 0 ≤ rate theta B d 0 := by
  have hprod : 0 ≤ (B - beta) * (200 + B + beta - 2 * theta) :=
    mul_nonneg (sub_nonneg.mpr hB) (by linarith)
  unfold rate
  nlinarith

/-- A near-rightmost mode at resonance strictly beats the unmodulated
    envelope. This does not assert existence of a rightmost zeta zero. -/
theorem resonant_gap (theta beta B gamma d : ℝ)
    (ht : 0 ≤ theta) (hb : beta ≤ B) (hB : B ≤ 1)
    (hnear : B - beta < d^2 / 400) :
    rate theta B d 0 < rate theta beta gamma gamma := by
  have hprod : 0 ≤ (B - beta) * (200 - B - beta + 2 * theta) :=
    mul_nonneg (sub_nonneg.mpr hb) (by linarith)
  unfold rate
  nlinarith

theorem resonant_positive (theta beta gamma : ℝ) (h : theta < beta) :
    0 < rate theta beta gamma gamma := by
  unfold rate
  nlinarith [sq_nonneg (beta - theta)]

/-- A nonnegative rescaled log coordinate outside the sparse window
    [4/5,6/5] has exponential suppression, with a remaining Gaussian
    factor for integrability. -/
theorem gaussian_window_tail (theta x : ℝ) (ht : 1/2 ≤ theta)
    (hx : 0 ≤ x) (hout : x ≤ 4/5 ∨ 6/5 ≤ x) :
    (1 - theta) * x - 50 * (x - 1)^2 ≤ -1 - 10 * (x - 1)^2 := by
  have hm := mul_nonneg (sub_nonneg.mpr ht) hx
  rcases hout with hlo | hhi
  · have hp : 0 ≤ (4/5 - x) * (6/5 - x) :=
      mul_nonneg (sub_nonneg.mpr hlo) (by linarith)
    nlinarith
  · have hp : 0 ≤ (x - 6/5) * (x - 6/5) :=
      mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hhi)
    nlinarith

end Nightfall.PhaseshiftGaussian
