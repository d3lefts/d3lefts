import Nightfall.QuantumModel
import Mathlib.Analysis.Complex.Norm

open scoped BigOperators
namespace Nightfall.Recoverability

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The operator-norm unit ball expressed without a choice of matrix norm:
    the matrix does not increase the squared Hilbert norm of any vector. -/
def IsContraction (W : Matrix R R ℂ) : Prop :=
  ∀ x : R → ℂ, (∑ i, Complex.normSq (∑ j, W i j * x j)) ≤
    ∑ j, Complex.normSq (x j)

def diagOperator (d : R → ℂ) : Matrix R R ℂ :=
  fun i j => if i=j then d i else 0

theorem contraction_diag_le (W : Matrix R R ℂ) (h : IsContraction W) (r : R) :
    ‖W r r‖ ≤ 1 := by
  classical
  have htest := h (fun i => if i = r then 1 else 0)
  have he (i : R) : (∑ j : R, W i j * (if j = r then 1 else 0)) = W i r := by
    simp [mul_ite]
  have hsum : (∑ i : R, Complex.normSq (W i r)) ≤ 1 := by
    simpa only [he, apply_ite Complex.normSq, Complex.normSq_zero, Complex.normSq_one,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using htest
  have hrr := (Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Complex.normSq_nonneg (W i r)) (Finset.mem_univ r)).trans hsum
  rw [Complex.normSq_eq_norm_sq] at hrr
  nlinarith [norm_nonneg (W r r)]

theorem diagOperator_contraction (d : R → ℂ) (h : ∀ r, ‖d r‖ ≤ 1) :
    IsContraction (diagOperator d) := by
  classical
  intro x
  have he (i : R) : (∑ j, diagOperator d i j * x j) = d i * x i := by
    simp [diagOperator, ite_mul]
  simp only [he, Complex.normSq_mul]
  apply Finset.sum_le_sum
  intro i _
  have hd : Complex.normSq (d i) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [h i, norm_nonneg (d i)]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) hd

noncomputable def polarCoefficient (z : ℂ) : ℂ :=
  if z = 0 then 0 else star z / (‖z‖ : ℂ)

theorem polarCoefficient_norm (z : ℂ) : ‖polarCoefficient z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [polarCoefficient,h]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
    simp [polarCoefficient,h, hn]

theorem polarCoefficient_mul (z : ℂ) :
    polarCoefficient z * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [polarCoefficient,h]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
    rw [polarCoefficient, if_neg h, div_mul_eq_mul_div]
    apply (div_eq_iff hn).mpr
    rw [show star z * z = (Complex.normSq z : ℂ) from Complex.normSq_eq_conj_mul_self.symm]
    rw [← Complex.norm_mul_self_eq_normSq]
    simp

/-- Exact trace-dual optimization on a diagonal cross matrix.
    The upper bound covers all contractions. A diagonal polar correction
    attains it. No singular-value or fidelity premise is assumed. -/
theorem diagonal_trace_dual (d : R → ℂ) :
    (∀ W : Matrix R R ℂ, IsContraction W →
      ‖∑ i, W i i * d i‖ ≤ ∑ i, ‖d i‖) ∧
    ∃ W : Matrix R R ℂ, IsContraction W ∧
      ‖∑ i, W i i * d i‖ = ∑ i, ‖d i‖ := by
  constructor
  · intro W h
    calc
      _ ≤ ∑ i, ‖W i i * d i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖d i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [Complex.norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (contraction_diag_le W h i)
  · let W := diagOperator (fun i => polarCoefficient (d i))
    refine ⟨W,diagOperator_contraction _ (fun i => polarCoefficient_norm _),?_⟩
    have he (i : R) : W i i * d i = (‖d i‖ : ℂ) := by
      simp [W,diagOperator,polarCoefficient_mul]
    simp only [he,← Complex.ofReal_sum, Complex.norm_real]
    exact abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (d i))

end Nightfall.Recoverability
