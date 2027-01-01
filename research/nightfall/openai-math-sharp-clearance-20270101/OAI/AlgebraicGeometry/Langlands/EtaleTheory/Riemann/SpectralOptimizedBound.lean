module
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.SpectralDeterminantGrowth

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.SpectralMomentRecovery
open scoped BigOperators

/-- Convolution with perturbation coefficient sequence (constant term zero).
The sequences here are weighted by the evaluation radius, or by z^n. -/
def conv (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ ij ∈ Finset.antidiagonal n, a ij.1*b ij.2

theorem norm_conv_prefix (a b : ℕ → ℂ) (M : ℕ) :
    ‖∑ n ∈ Finset.range (M+1), conv a b n‖ ≤
      ∑ n ∈ Finset.range (M+1), ∑ ij ∈ Finset.antidiagonal n, ‖a ij.1‖*‖b ij.2‖ := by
  unfold conv
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  simpa only [norm_mul] using norm_sum_le (Finset.antidiagonal n) (fun ij => a ij.1*b ij.2)

/-- Tunable-radius bound for a truncated noisy Taylor polynomial.
Use q_s=R/s, C_s=exp(B*s²/2) for noise, and independently q_r=R/r,
C_r=exp(B*r²/2) for truncation. The perturbation mass exp(E)-1 is exact
coefficient-majorant input. This removes the forced radius 2R and separates
the two optimization problems. -/
theorem optimized_finite_noisy_bound (a b : ℕ → ℂ) (D P : ℂ) (M : ℕ)
    (Cs qs Cr qr E : ℝ) (hCs : 0 ≤ Cs) (hCr : 0 ≤ Cr)
    (hqs : 0 ≤ qs) (hqs1 : qs < 1) (hqr : 0 ≤ qr) (hqr1 : qr < 1)
    (haS : ∀ n, ‖a n‖ ≤ Cs*qs^n) (haR : ∀ n, ‖a n‖ ≤ Cr*qr^n)
    (hb : (∑ k ∈ Finset.range (M+1), ‖b k‖) ≤ Real.exp E-1)
    (hD : HasSum a D)
    (hP : P = (∑ n ∈ Finset.range (M+1), a n) +
        ∑ n ∈ Finset.range (M+1), conv a b n) :
    ‖P-D‖ ≤ (Cs/(1-qs))*(Real.exp E-1)+Cr*qr^(M+1)/(1-qr) := by
  have hnoise := (norm_conv_prefix a b M).trans
    (spectral_convolution_error (fun n => ‖a n‖) (fun n => ‖b n‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) Cs qs E hqs hqs1 haS M hb hCs)
  have htail := (geometric_coeff_tail a Cr qr hCr hqr hqr1 haR (M+1)).2
  have hsplit := hD.summable.sum_add_tsum_nat_add (M+1)
  rw [hD.tsum_eq] at hsplit
  have hsplit' : D = (∑ n ∈ Finset.range (M+1), a n) + ∑' n, a (M+1+n) := by
    rw [← hsplit]
    congr 1
    apply tsum_congr
    intro n
    rw [Nat.add_comm n]
  have eq : P-D = (∑ n ∈ Finset.range (M+1), conv a b n) - ∑' n, a (M+1+n) := by
    rw [hP,hsplit']
    ring
  rw [eq]
  exact (norm_sub_le _ _).trans (add_le_add hnoise htail)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.SpectralMomentRecovery
