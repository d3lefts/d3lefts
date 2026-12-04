import GEOneQueryEffect

namespace Nightfall.GEv6.OneQuery
open Finset
noncomputable section

theorem overlap_le_bhattacharyya {A : Type*} [Fintype A]
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (E : A → A ≃ A) (d : A) :
    overlap p E d ≤ ∑ a, Real.sqrt (p a * p (E a d)) := by
  apply Finset.sum_le_sum
  intro a _
  let x := p a
  let y := p (E a d)
  change 2*x*y/(x+y) ≤ Real.sqrt (x*y)
  have hx : 0 ≤ x := hp _
  have hy : 0 ≤ y := hp _
  by_cases h : x+y = 0
  · simp [h, Real.sqrt_nonneg]
  apply (div_le_iff₀ (lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm h))).mpr
  have hs := Real.sq_sqrt (mul_nonneg hx hy)
  have ham : 2*Real.sqrt (x*y) ≤ x+y := by
    by_contra! hn
    have hh := mul_self_lt_mul_self (add_nonneg hx hy) hn
    nlinarith [sq_nonneg (x-y)]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (x*y)) (sub_nonneg.mpr ham)]

theorem effect_ratio_total {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (p : G → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (K : G → G → ℂ) (hK : IsEffect K) :
    (∑ d, frequencyRatio p translateEquiv (center K) d) ≤ 1/4 :=
  harmonic_ratio_total _ _ _ hp hp1 (center_norm_symm hK) (center_row_energy hK)

def pairMass (p : ℝ) (a : Fin 2) : ℝ := if a=0 then p else 1-p

def pairProjection (_ _ : Fin 2) : ℂ := 1/2

theorem pairProjection_effect : IsEffect pairProjection := by
  constructor
  · intro i j
    norm_num [pairProjection]
  · intro z
    simp [qform, Fin.sum_univ_two, pairProjection, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    <;> nlinarith [sq_nonneg ((z 0).re + (z 1).re), sq_nonneg ((z 0).im + (z 1).im)]
  · intro z
    simp [qform, Fin.sum_univ_two, pairProjection, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    <;> nlinarith [sq_nonneg ((z 0).re - (z 1).re), sq_nonneg ((z 0).im - (z 1).im)]

theorem two_label_sharp (p : ℝ) (hp : 0 < p) (hq : p < 1) :
    overlap (pairMass p) translateEquiv 1 = 4*p*(1-p) ∧
    harmonicCoeff (pairMass p) translateEquiv (center pairProjection) 1 =
      (Real.sqrt (p*(1-p)) : ℂ) ∧
    frequencyRatio (pairMass p) translateEquiv (center pairProjection) 1 = 1/4 := by
  have hv : overlap (pairMass p) translateEquiv 1 = 4*p*(1-p) := by
    norm_num [overlap, Fin.sum_univ_two, translateEquiv, pairMass, harmonic]
    <;> ring
  have hc : harmonicCoeff (pairMass p) translateEquiv (center pairProjection) 1 =
      (Real.sqrt (p*(1-p)) : ℂ) := by
    norm_num [harmonicCoeff, Fin.sum_univ_two, translateEquiv, pairMass, center, pairProjection,
      mul_comm (1-p) p]
    <;> ring
  refine ⟨hv, hc, ?_⟩
  rw [frequencyRatio, hv, hc, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  field_simp [ne_of_gt hp, ne_of_gt (sub_pos.mpr hq)]
  <;> ring

end
end Nightfall.GEv6.OneQuery
