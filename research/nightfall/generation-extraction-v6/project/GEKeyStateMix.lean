import GEFaithfulCorrelationCompact
import GEKeyBornMoments

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped ComplexOrder Kronecker
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def stateMix (ρ σ : Sq (I × J)) (t : ℝ) : Sq (I × J) :=
  ((1 - t : ℝ) : ℂ) • ρ + (t : ℂ) • σ

/-- The actual Born trace is linear in the mixed state. -/
theorem joint_trace_state_mix (ρ σ : Sq (I × J)) (t : ℝ)
    (X : Sq I) (Y : Sq J) :
    jointTrace (stateMix ρ σ t) X Y =
      ((1-t : ℝ) : ℂ) * jointTrace ρ X Y + (t : ℂ) * jointTrace σ X Y := by
  simp [stateMix, jointTrace, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]

/-- A mixed-state covariance decomposes into the two within-state
covariances and one product of differences of the means. -/
theorem covariance_mix_identity (t : ℝ) (x y x' y' z z' : ℂ) :
    (((1-t : ℝ) : ℂ) * z + (t : ℂ)*z') -
      star (((1-t : ℝ) : ℂ)*x + (t : ℂ)*x') *
        (((1-t : ℝ) : ℂ)*y + (t : ℂ)*y') =
    ((1-t : ℝ) : ℂ)*(z-star x*y) + (t : ℂ)*(z'-star x'*y') +
      (t : ℂ)*((1-t : ℝ) : ℂ)*star (x-x')*(y-y') := by
  simp only [star_add, star_mul, star_sub, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- Smoothing toward a full-rank state is full rank at every positive
weight. This will permit a fixed-copy limit without assuming positive
definiteness of the original input. -/
theorem state_mix_posDef (ρ σ : Sq (I × J)) (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : (stateMix ρ σ t).PosDef := by
  change ((1-t : ℝ) • ρ + t • σ).PosDef
  exact Matrix.PosDef.posSemidef_add (hρ.smul (sub_nonneg.mpr ht1)) (hσ.smul ht)

theorem state_mix_trace_one (ρ σ : Sq (I × J)) (hρ : ρ.trace = 1) (hσ : σ.trace = 1)
    (t : ℝ) : (stateMix ρ σ t).trace = 1 := by
  simp only [stateMix, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,hρ,hσ,mul_one]
  push_cast
  ring
end
end Nightfall.GEv6.FullRank
