import GEFaithfulCorrelation
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

/-- Trace inner products of simple product operators multiply. -/
theorem trace_pair_kronecker
    (ρ A B : Matrix I I ℂ) (σ C D : Matrix J J ℂ) :
    tracePair (ρ ⊗ₖ σ) (A ⊗ₖ C) (B ⊗ₖ D) =
      tracePair ρ A B * tracePair σ C D := by
  unfold tracePair
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

theorem kronecker_sub_left_square (A B : Matrix I I ℂ) (C : Matrix J J ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext i j
  simp only [Matrix.kronecker_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]

theorem kronecker_sub_right_square (A : Matrix I I ℂ) (B C : Matrix J J ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j
  simp only [Matrix.kronecker_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]

/-- Multiplicativity of certified positive-semidefinite Gram bounds. The
scalars are squared norm bounds, so no singular-vector choices are needed. -/
theorem kronecker_gram_gap_posSemidef
    (A : Matrix I J ℂ) (B : Matrix K L ℂ) (r s : ℝ) (hs : 0 ≤ s)
    (hA : (r • (1 : Matrix J J ℂ) - A.conjTranspose * A).PosSemidef)
    (hB : (s • (1 : Matrix L L ℂ) - B.conjTranspose * B).PosSemidef) :
    ((r*s) • (1 : Matrix (J × L) (J × L) ℂ) -
      (A ⊗ₖ B).conjTranspose * (A ⊗ₖ B)).PosSemidef := by
  have hS : (s • (1 : Matrix L L ℂ)).PosSemidef :=
    (Matrix.PosSemidef.one : (1 : Matrix L L ℂ).PosSemidef).smul hs
  have hG : (A.conjTranspose * A).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self A
  have h := (hA.kronecker hS).add (hG.kronecker hB)
  have eq : (r • (1 : Matrix J J ℂ) - A.conjTranspose * A) ⊗ₖ
          (s • (1 : Matrix L L ℂ)) +
        (A.conjTranspose * A) ⊗ₖ (s • (1 : Matrix L L ℂ) - B.conjTranspose * B) =
        (r*s) • (1 : Matrix (J × L) (J × L) ℂ) -
          (A ⊗ₖ B).conjTranspose * (A ⊗ₖ B) := by
    rw [kronecker_sub_left_square, kronecker_sub_right_square,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have he : (r • (1 : Matrix J J ℂ)) ⊗ₖ (s • (1 : Matrix L L ℂ)) =
        (r*s) • (1 : Matrix (J × L) (J × L) ℂ) := by
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.one_kronecker_one]
    rw [he]
    abel
  exact eq ▸ h

theorem matrix_trace_reindex (e : I ≃ J) (A : Matrix I I ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  exact e.symm.sum_comp (fun i => A i i)

theorem matrix_trace_pair_reindex (e : I ≃ J) (ρ A B : Matrix I I ℂ) :
    tracePair (Matrix.reindex e e ρ) (Matrix.reindex e e A) (Matrix.reindex e e B) =
      tracePair ρ A B := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  have hstar : (f A).conjTranspose = f A.conjTranspose := by
    ext i j
    rfl
  change (f ρ * ((f A).conjTranspose * f B)).trace = (ρ * (A.conjTranspose * B)).trace
  rw [hstar, ← map_mul, ← map_mul]
  exact matrix_trace_reindex e _
end
end Nightfall.GEv6.FullRank
