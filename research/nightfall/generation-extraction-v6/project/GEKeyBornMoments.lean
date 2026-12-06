import Mathlib

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped Kronecker
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Joint expectation of product operators before taking real parts. -/
def jointTrace (ρ : Matrix (I × J) (I × J) ℂ)
    (E : Matrix I I ℂ) (F : Matrix J J ℂ) : ℂ :=
  (ρ * (E ⊗ₖ F)).trace

theorem joint_trace_sub_left (ρ : Matrix (I × J) (I × J) ℂ)
    (E G : Matrix I I ℂ) (F : Matrix J J ℂ) :
    jointTrace ρ (E-G) F = jointTrace ρ E F - jointTrace ρ G F := by
  have h : (E-G) ⊗ₖ F = E ⊗ₖ F - G ⊗ₖ F := by
    ext i j
    simp only [Matrix.kronecker_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  simp only [jointTrace, h, Matrix.mul_sub, Matrix.trace_sub]

theorem joint_trace_sub_right (ρ : Matrix (I × J) (I × J) ℂ)
    (E : Matrix I I ℂ) (F H : Matrix J J ℂ) :
    jointTrace ρ E (F-H) = jointTrace ρ E F - jointTrace ρ E H := by
  have h : E ⊗ₖ (F-H) = E ⊗ₖ F - E ⊗ₖ H := by
    ext i j
    simp only [Matrix.kronecker_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]
  simp only [jointTrace, h, Matrix.mul_sub, Matrix.trace_sub]

theorem joint_trace_smul_left (ρ : Matrix (I × J) (I × J) ℂ)
    (a : ℂ) (E : Matrix I I ℂ) (F : Matrix J J ℂ) :
    jointTrace ρ (a • E) F = a * jointTrace ρ E F := by
  simp only [jointTrace, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]

theorem joint_trace_smul_right (ρ : Matrix (I × J) (I × J) ℂ)
    (a : ℂ) (E : Matrix I I ℂ) (F : Matrix J J ℂ) :
    jointTrace ρ E (a • F) = a * jointTrace ρ E F := by
  simp only [jointTrace, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]

theorem joint_trace_one (ρ : Matrix (I × J) (I × J) ℂ) :
    jointTrace ρ 1 1 = ρ.trace := by
  simp [jointTrace, Matrix.one_kronecker_one]

/-- Centering the two effects gives precisely the outcome covariance. -/
theorem joint_trace_centered_covariance (ρ : Matrix (I × J) (I × J) ℂ)
    (ht : ρ.trace = 1) (E : Matrix I I ℂ) (F : Matrix J J ℂ) (p q : ℂ)
    (hp : jointTrace ρ E 1 = p) (hq : jointTrace ρ 1 F = q) :
    jointTrace ρ (E - p • 1) (F - q • 1) = jointTrace ρ E F - p*q := by
  simp only [joint_trace_sub_left, joint_trace_sub_right, joint_trace_smul_left,
    joint_trace_smul_right, joint_trace_one, ht, hp, hq]
  ring

theorem joint_trace_centered_means (ρ : Matrix (I × J) (I × J) ℂ)
    (ht : ρ.trace = 1) (E : Matrix I I ℂ) (F : Matrix J J ℂ) (p q : ℂ)
    (hp : jointTrace ρ E 1 = p) (hq : jointTrace ρ 1 F = q) :
    jointTrace ρ (E - p • 1) 1 = 0 ∧ jointTrace ρ 1 (F - q • 1) = 0 := by
  simp [joint_trace_sub_left, joint_trace_sub_right, joint_trace_smul_left,
    joint_trace_smul_right, joint_trace_one, ht, hp, hq]

end
end Nightfall.GEv6.FullRank
