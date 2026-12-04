import GEConcreteShadow
import GEShadowLinear

/-! Concrete Shannon bounds and the implication from entropy equality
to the already implemented F* Fourier support restriction. -/
namespace Nightfall.GEv6
open Finset

theorem shadow_entropy_of_collision_cap (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (b : ℝ) (hb : (∑ x, (p x)^2) ≤ b) :
    -Real.log b ≤ entropy p := by
  have hx : ∃ x, 0 < p x := by
    by_contra! h
    have hn := Finset.sum_nonpos (fun x (_ : x ∈ (univ : Finset Mask16)) => h x)
    rw [hp1] at hn
    norm_num at hn
  obtain ⟨x, hx⟩ := hx
  have hpos : 0 < ∑ y, (p y)^2 :=
    (sq_pos_of_pos hx).trans_le
      (Finset.single_le_sum (fun y (_ : y ∈ (univ : Finset Mask16)) =>
        sq_nonneg (p y)) (mem_univ x))
  exact (neg_le_neg (Real.log_le_log hpos hb)).trans (entropy_ge_collision p hp hp1)

theorem order_four_shadow3_entropy_bits (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hv : shadowVanish 3 p) :
    9 ≤ entropy p / Real.log 2 := by
  have h := shadow_entropy_of_collision_cap p hp hp1 _
    (order_four_shadow3_collision p hp hp1 hv)
  have hlog : -Real.log (1/512 : ℝ) = 9 * Real.log 2 := by
    rw [show (1/512 : ℝ) = 1 / (2:ℝ)^9 by norm_num,
      Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity),
      Real.log_one, Real.log_pow]
    ring
  rw [hlog] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2 h

theorem order_four_shadow4_entropy_bits (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hv : shadowVanish 4 p) :
    Real.log (41984/5 : ℝ) / Real.log 2 ≤ entropy p / Real.log 2 := by
  have h := shadow_entropy_of_collision_cap p hp hp1 _
    (order_four_shadow4_collision p hp hp1 hv)
  have hlog : -Real.log (5/41984 : ℝ) = Real.log (41984/5 : ℝ) := by
    rw [Real.log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (41984:ℝ) ≠ 0),
      Real.log_div (by norm_num : (41984:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)]
    ring
  rw [hlog] at h
  exact div_le_div_of_nonneg_right h ((Real.log_pos (by norm_num : (1:ℝ) < 2)).le)

theorem order_four_shadow3_entropy_equality_collision (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hv : shadowVanish 3 p)
    (he : entropy p / Real.log 2 = 9) :
    (∑ x, (p x)^2) = 1/512 := by
  have hlogpos : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hH : entropy p = 9 * Real.log 2 := (div_eq_iff hlogpos.ne').mp he
  have hlog : -Real.log (1/512 : ℝ) = 9 * Real.log 2 := by
    rw [show (1/512 : ℝ) = 1 / (2:ℝ)^9 by norm_num,
      Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity),
      Real.log_one, Real.log_pow]
    ring
  have hc := order_four_shadow3_collision p hp hp1 hv
  by_contra hne
  have hlt : (∑ x, (p x)^2) < (1/512 : ℝ) := lt_of_le_of_ne hc hne
  have hx : ∃ x, 0 < p x := by
    by_contra! h
    have hn := Finset.sum_nonpos (fun x (_ : x ∈ (univ : Finset Mask16)) => h x)
    rw [hp1] at hn
    norm_num at hn
  obtain ⟨x, hx⟩ := hx
  have hpos : 0 < ∑ y, (p y)^2 :=
    (sq_pos_of_pos hx).trans_le
      (Finset.single_le_sum (fun y (_ : y ∈ (univ : Finset Mask16)) =>
        sq_nonneg (p y)) (mem_univ x))
  have hs : -Real.log (1/512 : ℝ) < -Real.log (∑ x, (p x)^2) :=
    neg_lt_neg (Real.log_lt_log hpos hlt)
  have hy := entropy_ge_collision p hp hp1
  linarith

theorem order_four_shadow3_entropy_equality_tight (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hv : shadowVanish 3 p)
    (he : entropy p / Real.log 2 = 9) (s : Mask16) (hs : s ≠ 0)
    (hfreq : realMaskWalsh p s ≠ 0) : isTightMask s :=
  shadow3_saturation_tight p hp hp1 hv
    (order_four_shadow3_entropy_equality_collision p hp hp1 hv he) s hs hfreq

end Nightfall.GEv6
