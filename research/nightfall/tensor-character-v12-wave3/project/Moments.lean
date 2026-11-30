import Models

namespace Nightfall.TensorCharacterV12.Wave3
open Finset Polynomial
set_option maxHeartbeats 8000000
theorem fourth_moment_step (r : ℕ) (a b A B C : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A ≤ 9^(r+1)*a^2) (hB : B ≤ 9^r*b^2)
    (hC : C ≤ 3*9^r*a*b) :
    A+6*C+B ≤ 9^(r+1)*(a+b)^2 := by
  have hpow : 0 ≤ (9:ℝ)^r := by positivity
  rw [pow_succ] at hA ⊢
  nlinarith only [hA,hB,hC,mul_nonneg hpow (sq_nonneg b)]

theorem root_influence_from_moments (a b c : ℝ) (r : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hCS : a^3 ≤ b^2*c) (hfour : c ≤ 9^r*a^2) :
    Real.sqrt a ≤ 3^r*b := by
  by_cases hz : a = 0
  · simp [hz]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
  have h1 : a^3 ≤ b^2*(9^r*a^2) :=
    hCS.trans (mul_le_mul_of_nonneg_left hfour (sq_nonneg _))
  have h2 : a ≤ 9^r*b^2 := by
    apply (le_of_mul_le_mul_right ?_ (by positivity : 0 < a^2))
    calc
      a*a^2 = a^3 := by ring
      _ ≤ _ := h1
      _ = (9^r*b^2)*a^2 := by ring
  have hs : (Real.sqrt a)^2 = a := Real.sq_sqrt ha
  have hpow : (3:ℝ)^r*(3:ℝ)^r = 9^r := by rw [← mul_pow]; norm_num
  have hright : ((3:ℝ)^r*b)^2 = 9^r*b^2 := by
    rw [mul_pow,pow_two ((3:ℝ)^r),hpow]
  have hp : 0 ≤ (3:ℝ)^r*b := by positivity
  nlinarith only [hs,h2,hright,hp,Real.sqrt_nonneg a,
    mul_nonneg (Real.sqrt_nonneg a) hp]

end Nightfall.TensorCharacterV12.Wave3
