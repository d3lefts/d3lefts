import GEKeyCenteredMix
import GEKeyDensityDom
import GEKeyUniformCov

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder Kronecker ComplexOrder
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Nonempty I] [Nonempty J]

theorem centered_psd_mean_shift_sq (ρ σ : Sq (I × J)) (X : Sq (I × J))
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (d : ℝ) (hd : (d • σ - ρ).PosSemidef) :
    ‖traceMean ρ X - traceMean σ X‖^2 ≤
      d * (tracePair σ (centerAtState σ X) (centerAtState σ X)).re := by
  rw [← trace_mean_center_other ρ σ X ht]
  exact density_mean_sq_le_energy ρ σ hρ ht d hd _

theorem state_mix_centered_energy (ρ σ X : Sq (I × J)) (t : ℝ)
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (hm : (stateMix ρ σ t).IsHermitian)
    (htρ : ρ.trace = 1) (htσ : σ.trace = 1) :
    let τ := stateMix ρ σ t
    (tracePair τ (centerAtState τ X) (centerAtState τ X)).re =
      (1-t)*(tracePair ρ (centerAtState ρ X) (centerAtState ρ X)).re +
      (t*(tracePair σ (centerAtState σ X) (centerAtState σ X)).re +
        t*(1-t)*‖traceMean ρ X - traceMean σ X‖^2) := by
  dsimp only
  rw [centered_pair_state_mix ρ σ X X t hρ hσ hm htρ htσ]
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

/-- If the smoothing state has zero centered covariance between these
operators, the original centered cap transfers uniformly to positive mixes. -/
theorem regularized_trace_pair_cap
    (ρ σ X Y : Sq (I × J)) (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (htρ : ρ.trace = 1) (htσ : σ.trace = 1)
    (d μ t : ℝ) (hd : 0 ≤ d) (hdom : (d • σ - ρ).PosSemidef)
    (hm : 0 ≤ μ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hzero : tracePair σ (centerAtState σ X) (centerAtState σ Y) = 0)
    (hcap : ‖tracePair ρ (centerAtState ρ X) (centerAtState ρ Y)‖ ≤
      μ * Real.sqrt (tracePair ρ (centerAtState ρ X) (centerAtState ρ X)).re *
        Real.sqrt (tracePair ρ (centerAtState ρ Y) (centerAtState ρ Y)).re) :
    let τ := stateMix ρ σ t
    ‖tracePair τ (centerAtState τ X) (centerAtState τ Y)‖ ≤
      max μ (d/(1+d)) *
      Real.sqrt (tracePair τ (centerAtState τ X) (centerAtState τ X)).re *
      Real.sqrt (tracePair τ (centerAtState τ Y) (centerAtState τ Y)).re := by
  dsimp only
  have hτ := (state_mix_posDef ρ σ hρ hσ t ht ht1).isHermitian
  rw [centered_pair_state_mix ρ σ X Y t hρ.isHermitian hσ.isHermitian hτ htρ htσ,
    state_mix_centered_energy ρ σ X t hρ.isHermitian hσ.isHermitian hτ htρ htσ,
    state_mix_centered_energy ρ σ Y t hρ.isHermitian hσ.isHermitian hτ htρ htσ,
    hzero, mul_zero, add_zero]
  have h1 := centered_psd_mean_shift_sq ρ σ X hρ htρ d hdom
  have h2 := centered_psd_mean_shift_sq ρ σ Y hρ htρ d hdom
  have h := regularized_covariance_uniform t (1-t) d μ _ _ _ _ _ _ _
    ht.le (sub_nonneg.mpr ht1) (by linarith) hd hm
    (adjoint_mul_self_trace_nonnegative ρ _ hρ)
    (adjoint_mul_self_trace_nonnegative ρ _ hρ)
    (adjoint_mul_self_trace_nonnegative σ _ hσ.posSemidef)
    (adjoint_mul_self_trace_nonnegative σ _ hσ.posSemidef) h1 h2 hcap
  push_cast at h ⊢
  simpa only [mul_assoc] using h

end
end Nightfall.GEv6.FullRank
