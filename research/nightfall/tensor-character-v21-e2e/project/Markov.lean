import Wave3Models

namespace Nightfall.TensorCharacterV12.Wave3
open Finset Polynomial
set_option maxHeartbeats 8000000
theorem unit_endpoint_markov (P : Polynomial ℝ) (n : ℕ)
    (hdeg : P.degree ≤ n)
    (hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    |(Polynomial.derivative P).eval 1| ≤ (n : ℝ)^2 := by
  have hu := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (P := P) (n := n) (k := 1) (x := 1) (by norm_num) hdeg hbound
  have hnegdeg : (-P).degree ≤ (n : WithBot ℕ) := by simpa using hdeg
  have hnegbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(-P).eval x| ≤ 1 := by
    intro x hx; simpa using hbound x hx
  have hl := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (P := -P) (n := n) (k := 1) (x := 1) (by norm_num) hnegdeg hnegbound
  have hT := Polynomial.Chebyshev.derivative_T_eval_one (R := ℝ) (n := (n : ℤ))
  simp only [Function.iterate_one] at hu hl
  rw [hT] at hu hl
  simp only [Polynomial.derivative_neg,Polynomial.eval_neg] at hl
  norm_cast at hu hl
  have hu' : (Polynomial.derivative P).eval 1 ≤ (n:ℝ)^2 := by simpa only [Nat.cast_pow] using hu
  have hl' : -(Polynomial.derivative P).eval 1 ≤ (n:ℝ)^2 := by simpa only [Nat.cast_pow] using hl
  exact abs_le.mpr ⟨by linarith, hu'⟩

theorem markov_zero (P : Polynomial ℝ) (d : ℕ) (M : ℝ)
    (hM : 0 < M) (hdeg : P.natDegree ≤ d)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |P.eval t| ≤ M) :
    |(Polynomial.derivative P).eval 0| ≤ 2*(d : ℝ)^2*M := by
  let F : Polynomial ℝ := C (1/2) - C (1/2)*X
  let Q : Polynomial ℝ := C M⁻¹ * P.comp F
  have hF : F.natDegree ≤ 1 := by
    unfold F
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hdQ : Q.natDegree ≤ d :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans
      (by simpa using Nat.mul_le_mul hdeg hF))
  have hbQ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1 := by
    intro x hx
    have hFx : F.eval x = (1-x)/2 := by simp [F]; ring
    have hx' : F.eval x ∈ Set.Icc (0:ℝ) 1 := by
      rw [hFx]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hb := hbound (F.eval x) hx'
    change |(C M⁻¹ * P.comp F).eval x| ≤ 1
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,abs_mul,abs_of_pos (inv_pos.mpr hM)]
    calc
      _ ≤ M⁻¹*M := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hM.le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hM)
  have hmark := unit_endpoint_markov Q d (Polynomial.natDegree_le_iff_degree_le.mp hdQ) hbQ
  have hder : (Polynomial.derivative Q).eval 1 = -(Polynomial.derivative P).eval 0/(2*M) := by
    unfold Q
    rw [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,Polynomial.derivative_comp]
    simp [F,Polynomial.eval_comp,Polynomial.derivative_mul]
    field_simp [ne_of_gt hM] <;> ring
  rw [hder,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*M)] at hmark
  have h := (div_le_iff₀ (by positivity : 0 < 2*M)).mp hmark
  linarith only [h,show (d:ℝ)^2*(2*M) = 2*(d:ℝ)^2*M by ring]

end Nightfall.TensorCharacterV12.Wave3
