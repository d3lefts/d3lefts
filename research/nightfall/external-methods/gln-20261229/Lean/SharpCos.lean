import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section
open Real Set
namespace Nightfall.GLN.Fourier

lemma cos_le_exp_neg_half_sq {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    cos x ≤ exp (-(x^2 / 2)) := by
  let f : ℝ → ℝ := fun t => exp (t^2/2) * cos t
  have hanti : AntitoneOn f (Icc 0 (π/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (π/2))
    · unfold f; fun_prop
    · unfold f; fun_prop
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Ioo (0 : ℝ) (π/2) := ht
      have hcos : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith only [ht'.1, pi_pos], ht'.2⟩
      have htan := le_tan ht'.1.le ht'.2
      rw [tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan
      have hder : HasDerivAt f (exp (t^2/2) * (t * cos t - sin t)) t := by
        have hpow : HasDerivAt (fun s : ℝ => s^2/2) t t := by
          convert ((hasDerivAt_id t).pow 2).div_const (2 : ℝ) using 1 <;> simp <;> ring
        convert (hpow.exp.mul (hasDerivAt_cos t)) using 1 <;> ring
      rw [hder.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr htan)
  have hle : f x ≤ f 0 := hanti ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hx,hx'⟩ hx
  change exp (x^2/2) * cos x ≤ exp ((0:ℝ)^2/2) * cos 0 at hle
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, exp_zero, cos_zero, mul_one] at hle
  rw [exp_neg, ← one_div]
  exact (le_div_iff₀ (exp_pos _)).2 (by simpa [mul_comm] using hle)

lemma cos_sq_le_exp_neg_sq {x : ℝ} (hx : |x| ≤ π / 2) :
    cos x ^ 2 ≤ exp (-(x^2)) := by
  have h := cos_le_exp_neg_half_sq (abs_nonneg x) hx
  have hc : 0 ≤ cos |x| := cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg x, pi_pos], hx⟩
  have hsq : cos |x| ^ 2 ≤ exp (-(|x|^2/2)) ^ 2 := by
    nlinarith [exp_pos (-(|x|^2/2)), mul_nonneg hc (sub_nonneg.mpr h), mul_nonneg (exp_pos (-(|x|^2/2))).le (sub_nonneg.mpr h)]
  rw [cos_abs, sq_abs] at hsq
  calc
    cos x ^ 2 ≤ exp (-(x^2/2)) ^ 2 := hsq
    _ = exp (-(x^2)) := by rw [pow_two, ← exp_add]; congr 1; ring

lemma pi_gt_312 : (3.12 : ℝ) < π := by
  have hs := Real.sin_le (show 0 ≤ π/16 by positivity)
  rw [sin_pi_div_sixteen] at hs
  have s2 : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by positivity)
  have hs2 : √(2:ℝ) < 1.41422 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hs3 : √(2 + √(2:ℝ)) < 1.8478 := by
    have hsq : (√(2 + √(2:ℝ)))^2 = 2 + √(2:ℝ) := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (2 + √(2:ℝ))]
  have hp : (0:ℝ) ≤ 2-√(2+√(2:ℝ)) := by linarith
  have hsq : (√(2-√(2+√(2:ℝ))))^2 = 2-√(2+√(2:ℝ)) := Real.sq_sqrt hp
  have hlow : (0.39:ℝ) < √(2-√(2+√(2:ℝ))) := by nlinarith [Real.sqrt_nonneg (2-√(2+√(2:ℝ)))]
  linarith

#print axioms cos_le_exp_neg_half_sq
#print axioms cos_sq_le_exp_neg_sq
#print axioms pi_gt_312
end Nightfall.GLN.Fourier
