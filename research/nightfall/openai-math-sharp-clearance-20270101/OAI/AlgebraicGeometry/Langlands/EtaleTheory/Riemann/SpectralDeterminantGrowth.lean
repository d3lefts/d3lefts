module
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.SpectralCoefficientBudget
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.SpectralMomentRecovery
open scoped BigOperators
open Filter Metric

def regularizedFactor (w : ℂ) : ℂ := (1-w)*Complex.exp w

/-- Genus-one regularization has a Gaussian global growth envelope. -/
theorem regularizedFactor_norm (w : ℂ) : ‖regularizedFactor w‖ ≤ Real.exp (‖w‖^2/2) := by
  have eq : ‖(1:ℂ)-w‖^2 = 1-2*w.re+‖w‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  have hb := Real.add_one_le_exp (‖w‖^2-2*w.re)
  have h1 : ‖(1:ℂ)-w‖^2 ≤ Real.exp (‖w‖^2-2*w.re) := by linarith
  have h2 : ‖regularizedFactor w‖^2 ≤ (Real.exp (‖w‖^2/2))^2 := by
    unfold regularizedFactor
    rw [norm_mul,Complex.norm_exp,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
    calc
      _ ≤ Real.exp (‖w‖^2-2*w.re) * Real.exp (2*w.re) := by
        apply mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (2*(‖w‖^2/2)) := by rw [← Real.exp_add]; congr 1; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le h2

/-- Uniform Gaussian envelope for every finite partial determinant; independent
of the number of spectral points. -/
theorem determinant_partial_norm {α : Type*} (s : Finset α) (u : α → ℂ) (z : ℂ)
    (B : ℝ) (hB : ∑ j ∈ s, ‖u j‖^2 ≤ B) :
    ‖∏ j ∈ s, regularizedFactor (z*u j)‖ ≤ Real.exp (B*‖z‖^2/2) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ j ∈ s, Real.exp (‖z*u j‖^2/2) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => regularizedFactor_norm _)
    _ = Real.exp ((∑ j ∈ s, ‖u j‖^2)*‖z‖^2/2) := by
      rw [← Real.exp_sum]
      congr 1
      simp only [div_eq_mul_inv]
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_mul]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB (sq_nonneg _)) (by norm_num))

/-- The same envelope passes to an existing infinite determinant product.
The only analytic interface needed here is convergence of that product. -/
theorem determinant_limit_norm {α : Type*} (u : α → ℂ) (z D : ℂ)
    (B : ℝ) (hs : Summable (fun j => ‖u j‖^2))
    (hB : ∑' j, ‖u j‖^2 ≤ B)
    (hD : HasProd (fun j => regularizedFactor (z*u j)) D) :
    ‖D‖ ≤ Real.exp (B*‖z‖^2/2) := by
  apply le_of_tendsto hD.norm
  apply Filter.Eventually.of_forall
  intro s
  exact determinant_partial_norm s u z B
    ((hs.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans hB)

/-- Cauchy gives the precise coefficient envelope used in the optimized-tail
bound. The holomorphic determinant construction supplies DiffContOnCl. -/
def taylorCoefficient (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

theorem cauchy_weighted_coeff (f : ℂ → ℂ) (r R C : ℝ) (hr : 0 < r) (hR : 0 ≤ R)
    (hf : DiffContOnCl ℂ f (ball 0 r)) (hC : ∀ z ∈ sphere 0 r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖taylorCoefficient f n‖*R^n ≤ C*(R/r)^n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC
  unfold taylorCoefficient
  rw [norm_div,Complex.norm_natCast,div_pow,div_mul_eq_mul_div]
  have hfac : 0 < (n.factorial:ℝ) := by positivity
  have h1 : ‖iteratedDeriv n f 0‖ / (n.factorial : ℝ) ≤ C/r^n := by
    apply (div_le_iff₀ hfac).2
    calc
      _ ≤ n.factorial * C / r^n := h
      _ = C/r^n*n.factorial := by ring
  rw [mul_div_assoc] at *
  calc
    _ = (‖iteratedDeriv n f 0‖ / (n.factorial:ℝ))*R^n := by ring
    _ ≤ C/r^n*R^n := mul_le_mul_of_nonneg_right h1 (pow_nonneg hR _)
    _ = _ := by ring

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.SpectralMomentRecovery
