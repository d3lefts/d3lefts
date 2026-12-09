import Mathlib

namespace Nightfall.GEv6.InjectionLaw

noncomputable def gridPerturbation (D i j : ℝ) : ℝ := 2*i^2*j^2/(D^3 * |i ^ 2 - j ^ 2|)

theorem grid_perturbation_le_harmonic (D i j : ℝ)
    (hD : 0 < D) (hi : 0 < i) (hj : 0 < j) (hij : i ≠ j) (hjd : j ≤ D) :
    gridPerturbation D i j ≤ (2*i^2/(D*(i+D))) / |i - j| := by
  have hgap : 0 < |i - j| := abs_pos.mpr (sub_ne_zero.mpr hij)
  have hs : 0 < i+j := add_pos hi hj
  have ht : 0 < i+D := add_pos hi hD
  have hsquare : |i ^ 2 - j ^ 2| = |i - j| * (i+j) := by
    rw [show i^2-j^2 = (i-j)*(i+j) by ring,abs_mul,abs_of_pos hs]
  have hfac : j^2*(i+D) ≤ D^2*(i+j) := by
    have h := mul_nonneg (sub_nonneg.mpr hjd)
      (add_nonneg (mul_nonneg hi.le (add_nonneg hD.le hj.le)) (mul_nonneg hD.le hj.le))
    nlinarith only [h]
  have hbase : j^2/(i+j) ≤ D^2/(i+D) :=
    (div_le_div_iff₀ hs ht).2 hfac
  have h := mul_le_mul_of_nonneg_left hbase (show 0 ≤ 2*i^2/(D^3 * |i - j|) by positivity)
  unfold gridPerturbation
  rw [hsquare]
  calc
    _ = (2*i^2/(D^3*|i - j|))*(j^2/(i+j)) := by field_simp <;> ring
    _ ≤ (2*i^2/(D^3 * |i - j|))*(D^2/(i+D)) := h
    _ = _ := by field_simp <;> ring

/-- Nearest integer indices still leave at least 1/D of every
denominator; the rounding product can therefore be bounded safely. -/
theorem grid_perturbation_le_one_sub_inv (D i j : ℝ)
    (hi : 0 < i) (hstep : i+1 ≤ j) (hjd : j ≤ D) :
    gridPerturbation D i j ≤ 1-1/D := by
  have hj : 0 < j := by linarith
  have hD : 0 < D := hj.trans_le hjd
  have hj1 : 0 ≤ j-1 := by linarith
  have hD1 : 0 ≤ D-1 := by linarith
  have hij : i < j := by linarith
  have hsq : 0 < j^2-i^2 := by nlinarith [mul_pos (sub_pos.mpr hij) (add_pos hi hj)]
  have h0 : i^2 ≤ (j-1)^2 := pow_le_pow_left₀ hi.le (by linarith) 2
  have h1 : 2*i^2 ≤ (j-1)*(j^2-i^2) := by
    have hh := mul_le_mul_of_nonneg_left h0 (show 0 ≤ j+1 by positivity)
    nlinarith [hh]
  have h2 : 2*i^2/(j^2-i^2) ≤ j-1 := (div_le_iff₀ hsq).2 (by linarith)
  have h3 : j^2*(j-1) ≤ D^2*(D-1) :=
    mul_le_mul (pow_le_pow_left₀ hj.le hjd 2) (by linarith) hj1 (sq_nonneg D)
  unfold gridPerturbation
  rw [abs_of_neg (by linarith : i^2-j^2 < 0), show -(i^2-j^2) = j^2-i^2 by ring]
  calc
    _ = (j^2/D^3)*(2*i^2/(j^2-i^2)) := by field_simp <;> ring
    _ ≤ (j^2/D^3)*(j-1) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (j^2*(j-1))/D^3 := by ring
    _ ≤ (D^2*(D-1))/D^3 := div_le_div_of_nonneg_right h3 (by positivity)
    _ = _ := by field_simp <;> ring

end Nightfall.GEv6.InjectionLaw
