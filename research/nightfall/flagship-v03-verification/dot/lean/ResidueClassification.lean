import ShiftedResidue
import Mathlib.NumberTheory.LSeries.Nonvanishing

open Complex ArithmeticFunction
open scoped BigOperators ArithmeticFunction
namespace Nightfall.PrimeZeta

/-- The compatible interface between Mathlib's RH and critical-strip zeros. -/
theorem critical_line_of_mathlib_RH (hRH : RiemannHypothesis) {z : ℂ}
    (hz : riemannZeta z = 0) (hl : 0 < z.re) (hu : z.re < 1) : z.re = 1/2 := by
  apply hRH z hz
  · rintro ⟨n,rfl⟩
    norm_num [Complex.mul_re, Complex.add_re] at hl
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · intro he
    rw [he] at hu
    norm_num at hu

theorem re_dilation_nat (w : ℂ) (m : ℕ) : ((m:ℂ)*w).re = (m:ℝ)*w.re := by simp [mul_re]

theorem im_dilation_ne_zero (w : ℂ) (m : ℕ) (hm : m ≠ 0) (hw : w.im ≠ 0) :
    (m : ℂ) * w ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [mul_im] at him
  exact him.elim hm hw

/-- Terms outside the finite cutoff really vanish, independent of RH. -/
theorem scaledResidue_zero_beyond (w : ℂ) (hw : w.im ≠ 0)
    (a : ℝ) (ha : 0 < a) (hwa : a < w.re) (N : ℕ) (hN : 2 ≤ (N:ℝ)*a)
    (m : ℕ) (hm : N ≤ m) : scaledResidue w m = 0 := by
  by_cases hm0 : m = 0
  · subst m; simp [scaledResidue]
  have hre : 1 ≤ ((m:ℂ)*w).re := by
    rw [re_dilation_nat]
    have hNm : (N : ℝ) ≤ m := by exact_mod_cast hm
    have ha' : (N:ℝ)*a ≤ (m:ℝ)*a := mul_le_mul_of_nonneg_right hNm ha.le
    have hw' : (m:ℝ)*a ≤ (m:ℝ)*w.re := mul_le_mul_of_nonneg_left hwa.le (by positivity)
    linarith
  have hζ := analyticOn_riemannZeta _ (im_dilation_ne_zero w m hm0 hw)
  have hOrd := hζ.analyticOrderAt_eq_zero.mpr (riemannZeta_ne_zero_of_one_le_re hre)
  simp [scaledResidue, analyticOrderNatAt, hOrd]

theorem local_residue_singleton_of_RH (hRH : RiemannHypothesis)
    (w : ℂ) (hw : w.im ≠ 0) (a : ℝ) (ha : 0 < a) (hwa : a < w.re)
    (N : ℕ) (hN : 2 ≤ (N:ℝ)*a) (n : ℕ) (hn : n ≠ 0)
    (hz : riemannZeta ((n:ℂ)*w) = 0) :
    (∑ m ∈ Finset.range N, scaledResidue w m) = scaledResidue w n := by
  have hw0 := ha.trans hwa
  have hre (m : ℕ) (hm : m ≠ 0) : 0 < ((m:ℂ)*w).re := by
    rw [re_dilation_nat]
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) hw0
  have hlt (m : ℕ) (h : riemannZeta ((m:ℂ)*w) = 0) : ((m:ℂ)*w).re < 1 := by
    by_contra! hh
    exact riemannZeta_ne_zero_of_one_le_re hh h
  have hnN : n < N := by
    by_contra! hh
    have hNm : (N : ℝ) ≤ n := by exact_mod_cast hh
    have ha' := mul_le_mul_of_nonneg_right hNm ha.le
    have hw' : (n:ℝ)*a ≤ (n:ℝ)*w.re := mul_le_mul_of_nonneg_left hwa.le (by positivity)
    have h := hlt n hz
    rw [re_dilation_nat] at h
    linarith
  refine Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hnN) ?_
  intro m hm hmn
  by_cases hm0 : m = 0
  · subst m; simp [scaledResidue]
  have hzm : riemannZeta ((m:ℂ)*w) ≠ 0 := by
    intro hh
    have hmre := critical_line_of_mathlib_RH hRH hh (hre m hm0) (hlt m hh)
    have hnre := critical_line_of_mathlib_RH hRH hz (hre n hn) (hlt n hz)
    rw [re_dilation_nat] at hmre hnre
    have he : (m:ℝ)*w.re = (n:ℝ)*w.re := hmre.trans hnre.symm
    have heq := mul_right_cancel₀ hw0.ne' he
    exact hmn (by exact_mod_cast heq)
  have hord := (analyticOn_riemannZeta _ (im_dilation_ne_zero w m hm0 hw)).analyticOrderAt_eq_zero.mpr hzm
  simp [scaledResidue,analyticOrderNatAt,hord]

theorem normalizedDerivative_removable_iff_not_squarefree_of_RH (hRH : RiemannHypothesis)
    (s : ℂ) (hs : s.im ≠ 0) (a : ℝ) (ha : 0 < a) (hsa : a < (s+1).re)
    (N : ℕ) (hN : 2 ≤ (N:ℝ)*a) (n : ℕ) (hn : n ≠ 0)
    (hz : riemannZeta ((n:ℂ)*(s+1)) = 0) :
    HasHolomorphicExtensionAt continuedNormalizedDerivative s ↔ ¬Squarefree n := by
  have hi : (s+1).im ≠ 0 := by simpa using hs
  have hone := im_dilation_ne_zero (s+1) n hn hi
  have hζ := analyticOn_riemannZeta _ hone
  have hr : analyticOrderNatAt riemannZeta ((n:ℂ)*(s+1)) ≠ 0 := by
    intro he
    have he' := Nat.cast_analyticOrderNatAt (zeta_order_finite hone)
    rw [he] at he'
    exact (hζ.analyticOrderAt_ne_zero.mpr hz) (by simpa using he'.symm)
  have hrC : (analyticOrderNatAt riemannZeta ((n:ℂ)*(s+1)) : ℂ) ≠ 0 := by exact_mod_cast hr
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [normalizedDerivative_removable_iff s hs a ha hsa N hN,
    local_residue_singleton_of_RH hRH (s+1) hi a ha hsa N hN n hn hz, scaledResidue,
    div_eq_zero_iff, or_iff_left hnC, mul_eq_zero, or_iff_left hrC]
  exact Int.cast_eq_zero.trans (by simpa only [not_not] using not_congr (moebius_ne_zero_iff_squarefree (n := n)))

#print axioms local_residue_singleton_of_RH
#print axioms normalizedDerivative_removable_iff_not_squarefree_of_RH
end Nightfall.PrimeZeta
