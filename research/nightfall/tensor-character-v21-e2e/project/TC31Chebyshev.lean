import NullityProjection
import AaronsonAmbainis.Row.Extension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

namespace Nightfall.TC31
open Finset Polynomial
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval sign)
noncomputable section
set_option maxHeartbeats 20000000
variable {I : Type*} [Fintype I] [DecidableEq I]

def realEval (p : Coeff I) (w : I → ℝ) : ℝ :=
  ∑ S : Finset I, p S * ∏ i ∈ S, w i

def radial (p : Coeff I) (w : I → ℝ) : Polynomial ℝ :=
  ∑ S : Finset I, C (p S * ∏ i ∈ S, w i / 2) * X ^ S.card

theorem radial_degree (p : Coeff I) (w : I → ℝ) (d : ℕ)
    (hp : Degree p d) : (radial p w).natDegree ≤ d := by
  unfold radial
  refine natDegree_sum_le_of_forall_le _ _ (fun S _ => ?_)
  by_cases hS : S.card ≤ d
  · exact (natDegree_C_mul_le _ _).trans (by simpa using hS)
  · rw [hp S (not_le.mp hS),zero_mul,C_0,zero_mul]
    simp

theorem radial_eval (p : Coeff I) (w : I → ℝ) (t : ℝ) :
    (radial p w).eval t = realEval p (fun i => t * (w i / 2)) := by
  unfold radial realEval
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro S _
  rw [eval_mul,eval_C,eval_pow,eval_X,Finset.prod_mul_distrib,Finset.prod_const]
  ring

theorem realEval_cube (p : Coeff I) (x : I → Bool) :
    realEval p (fun i => sign (x i)) = ambientEval x p := rfl

theorem unit_realEval_bound (p : Coeff I) (hp : Bounded p 1)
    (w : I → ℝ) (hw : ∀ i, |w i| ≤ 1) : |realEval p w| ≤ 1 := by
  unfold realEval
  apply AaronsonAmbainis.Row.abs_multilinear_le_one p _ w hw
  intro z
  have hz := hp (fun i => !z i)
  have he : (∑ S : Finset I, p S * AaronsonAmbainis.chi S z) =
      ambientEval (fun i => !z i) p := by
    change _ = ∑ S : Finset I, p S * ∏ i ∈ S, sign (!z i)
    apply Finset.sum_congr rfl
    intro S _
    congr 1
    rw [AaronsonAmbainis.Row.chi_eq_prod_sgn]
    apply Finset.prod_congr rfl
    intro i _
    cases z i <;> simp [sign]
  rwa [he]

def chebAtTwo (d : ℕ) : ℝ := (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval 2

theorem unit_offcube_bound (p : Coeff I) (d : ℕ) (hd : Degree p d)
    (hp : Bounded p 1) (w : I → ℝ) (hw : ∀ i, |w i| ≤ 2) :
    |realEval p w| ≤ chebAtTwo d := by
  have hdeg := Polynomial.natDegree_le_iff_degree_le.mp (radial_degree p w d hd)
  have hbound : ∀ t ∈ Set.Icc (-1:ℝ) 1, |(radial p w).eval t| ≤ 1 := by
    intro t ht
    rw [radial_eval]
    apply unit_realEval_bound p hp
    intro i
    rw [abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h1 : |t| ≤ 1 := abs_le.mpr ht
    have h2 : |w i| / 2 ≤ 1 := by linarith [hw i]
    calc
      _ ≤ 1 * (|w i| / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 := by simpa using h2
  have hu := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (P := radial p w) (n := d) (k := 0) (x := 2) (by norm_num) hdeg hbound
  have hn : (-(radial p w)).degree ≤ (d : WithBot ℕ) := by simpa using hdeg
  have hnb : ∀ t ∈ Set.Icc (-1:ℝ) 1, |(-(radial p w)).eval t| ≤ 1 := by
    intro t ht
    simpa using hbound t ht
  have hl := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (P := -(radial p w)) (n := d) (k := 0) (x := 2) (by norm_num) hn hnb
  simp only [Function.iterate_zero, id_eq, Polynomial.eval_neg] at hu hl
  have h := abs_le.mpr (show -chebAtTwo d ≤ (radial p w).eval 2 ∧
      (radial p w).eval 2 ≤ chebAtTwo d from ⟨by unfold chebAtTwo; linarith,hu⟩)
  rw [radial_eval] at h
  have hscale : (fun i : I => (2 : ℝ) * (w i / 2)) = w := by
    funext i
    ring
  simpa only [hscale] using h

theorem chebAtTwo_nonneg (d : ℕ) : 0 ≤ chebAtTwo d := by
  have hp : Degree (fun _ : Finset Unit => (0:ℝ)) d := fun _ _ => rfl
  have hb : Bounded (fun _ : Finset Unit => (0:ℝ)) 1 := by
    intro x
    change |∑ S : Finset Unit, 0 * ∏ i ∈ S, sign (x i)| ≤ 1
    simp
  have h := unit_offcube_bound (fun _ : Finset Unit => (0:ℝ)) d hp hb
    (fun _ => 0) (by simp)
  simpa [realEval] using h

theorem normProduct_ge_one (B : ℝ) (hB : 0 ≤ B) (j : ℕ) :
    1 ≤ normProduct B j := by
  induction j with
  | zero => simp [normProduct]
  | succ j ih =>
    have hf : 1 ≤ normFactor B (j+1) := by
      unfold normFactor
      have h := div_nonneg hB (denominator_pos (j+1) (by omega)).le
      linarith
    rw [normProduct]
    calc
      1 = (1:ℝ)*1 := by ring
      _ ≤ normProduct B j * normFactor B (j+1) :=
        mul_le_mul ih hf zero_le_one (by linarith)

end
end Nightfall.TC31
#print axioms Nightfall.TC31.unit_offcube_bound
#print axioms Nightfall.TC31.normProduct_ge_one
