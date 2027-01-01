module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.SpectralMomentRecovery
open scoped BigOperators

/-- Multivariate convolution mass budget (finite low-order coefficient
truncation): no extra loss from treating each coefficient separately. -/
theorem convolution_mass (a b : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (M : ℕ) :
    (∑ n ∈ Finset.range (M+1), ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2) ≤
      (∑ n ∈ Finset.range (M+1), a n) * (∑ n ∈ Finset.range (M+1), b n) := by
  classical
  rw [Finset.sum_sigma',Finset.sum_mul_sum,← Finset.sum_product (Finset.range (M+1)) (Finset.range (M+1)) (fun p => a p.1*b p.2)]
  apply Finset.sum_le_sum_of_injOn (fun p : Sigma (fun _ : ℕ => ℕ × ℕ) => p.2)
  · intro p hp q hq eq
    obtain ⟨hpn,hp⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hqn,hq⟩ := Finset.mem_sigma.mp hq
    have hp' := Finset.mem_antidiagonal.mp hp
    have hq' := Finset.mem_antidiagonal.mp hq
    have e : p.1 = q.1 := by simpa [eq,hq'] using hp'.symm
    exact Sigma.ext e (by simpa using eq)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hqn,hq⟩ := Finset.mem_sigma.mp hq
    have hq' := Finset.mem_antidiagonal.mp hq
    have hn := Finset.mem_range.mp hqn
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  · intro p hp
    exact le_rfl
  · intro p hp _
    exact mul_nonneg (ha _) (hb _)

/-- Cauchy coefficient envelope implies a geometric tail bound for every radius
ratio strictly smaller than one. The analytic source of C is a separate theorem. -/
theorem geometric_coeff_tail (a : ℕ → ℂ) (C q : ℝ) (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hq1 : q < 1) (h : ∀ n, ‖a n‖ ≤ C*q^n) (M : ℕ) :
    Summable (fun n : ℕ => a (M+n)) ∧
    ‖∑' n : ℕ, a (M+n)‖ ≤ C*q^M/(1-q) := by
  have hle (n : ℕ) : ‖a (M+n)‖ ≤ (C*q^M)*q^n := by
    simpa [pow_add,mul_assoc] using h (M+n)
  have hs := (hasSum_geometric_of_lt_one hq hq1).summable.mul_left (C*q^M)
  have hn : Summable (fun n : ℕ => ‖a (M+n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs
  refine ⟨Summable.of_norm_bounded hs hle,?_⟩
  calc
    _ ≤ ∑' n : ℕ, ‖a (M+n)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, C*q^M*q^n := hn.tsum_le_tsum hle hs
    _ = C*q^M/(1-q) := by rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1,div_eq_mul_inv]

theorem geometric_coeff_prefix (a : ℕ → ℝ) (C q : ℝ) (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hq1 : q < 1) (h : ∀ n, a n ≤ C*q^n) (M : ℕ) :
    (∑ n ∈ Finset.range (M+1), a n) ≤ C/(1-q) := by
  have hs := (hasSum_geometric_of_lt_one hq hq1).summable.mul_left C
  calc
    _ ≤ ∑ n ∈ Finset.range (M+1), C*q^n := Finset.sum_le_sum fun n _ => h n
    _ ≤ ∑' n : ℕ, C*q^n := hs.sum_le_tsum _ (fun n _ => mul_nonneg hC (pow_nonneg hq _))
    _ = C/(1-q) := by rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1,div_eq_mul_inv]

/-- Independent noise factor and determinant coefficient mass multiply.
This is applicable to a truncated exponential perturbation with coefficient
majorant exp(S)-1, without the original 2R-per-moment amplification. -/
theorem spectral_convolution_error (a b : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (C q E : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ n, a n ≤ C*q^n) (M : ℕ)
    (hbMass : (∑ k ∈ Finset.range (M+1), b k) ≤ Real.exp E-1)
    (hC : 0 ≤ C) :
    (∑ n ∈ Finset.range (M+1), ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2) ≤
      (C/(1-q))*(Real.exp E-1) := by
  apply (convolution_mass a b ha hb M).trans
  have hpos : 0 ≤ ∑ k ∈ Finset.range (M+1), b k := Finset.sum_nonneg fun i _ => hb i
  exact mul_le_mul (geometric_coeff_prefix a C q hC hq hq1 h M) hbMass hpos
    (div_nonneg hC (by linarith))

/-- Sharp finite algebraic determinant perturbation certificate: if the true
reference is separated by L and the combined certified error is smaller than L,
the recovered scalar cannot vanish. Rouché uses this strict margin on contours. -/
theorem nonvanishing_margin (d p : ℂ) (E L : ℝ) (hE : ‖p-d‖ ≤ E) (hL : L ≤ ‖d‖)
    (hlt : E < L) : p ≠ 0 ∧ ‖p-d‖ < ‖d‖ := by
  refine ⟨?_,hE.trans_lt (hlt.trans_le hL)⟩
  intro hp
  rw [hp,zero_sub,norm_neg] at hE
  linarith

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.SpectralMomentRecovery
