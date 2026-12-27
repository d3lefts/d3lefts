import PresentedRootTable
import Mathlib.LinearAlgebra.Matrix.Adjugate

open scoped BigOperators Matrix
open Module
namespace Nightfall.FiniteClassification

def companionQ {d : ℕ} (c : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of (fun i j => if j.val + 1 = d then -(c i : ℚ)
    else if i.val = j.val + 1 then 1 else 0)

def presentedGram {d : ℕ} (c : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of (fun i j => Matrix.trace (companionQ c ^ (j.val + i.val)))

def rationalInverse {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℚ :=
  A.det⁻¹ • A.adjugate

variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

theorem companionQ_eq (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K)*pb.gen^i.val = 0) :
    companionQ c = Algebra.leftMulMatrix pb.basis pb.gen := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, pb.basis_eq_pow, ← pow_succ']
  change (if j.val + 1 = pb.dim then -(c i : ℚ) else if i.val = j.val + 1 then 1 else 0) =
    pb.basis.repr (pb.gen ^ (j.val + 1)) i
  split
  · rename_i hk
    have hlast : pb.gen ^ (j.val + 1) = ∑ l : Fin pb.dim, (-(c l : ℚ)) • pb.basis l := by
      rw [hk, eq_neg_of_add_eq_zero_left hθ, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      simp [pb.basis_eq_pow, Algebra.smul_def]
    change -(c i : ℚ) = pb.basis.coord i (pb.gen ^ (j.val+1))
    rw [hlast, map_sum]
    simp only [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [hl, hl.symm]
    · simp
  · rename_i hk
    have hj : j.val + 1 < pb.dim := by omega
    let l : Fin pb.dim := ⟨j.val + 1,hj⟩
    have e : pb.gen ^ (j.val + 1) = pb.basis l := (pb.basis_eq_pow l).symm
    rw [e, Basis.repr_self, Finsupp.single_apply]
    by_cases hi : i.val = j.val + 1
    · have he : i = l := Fin.ext hi
      rw [if_pos hi, he, if_pos rfl]
    · have hne : i ≠ l := fun h => hi (congrArg Fin.val h)
      simp [hi, hne, Ne.symm hne]

theorem presentedGram_eq (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K)*pb.gen^i.val = 0) :
    presentedGram c = traceGram pb.basis := by
  ext i j
  rw [traceGram_powerBasis_companion, ← companionQ_eq pb c hθ]
  rfl

theorem rationalInverse_presentedGram_certificate (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K)*pb.gen^i.val = 0) :
    rationalInverse (presentedGram c) * traceGram pb.basis = 1 := by
  have hdet : (traceGram pb.basis).det ≠ 0 := by
    have h := congrArg Matrix.det (traceGram_mul_inverse pb.basis)
    rw [Matrix.det_mul, Matrix.det_one] at h
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  rw [presentedGram_eq pb c hθ, rationalInverse, Matrix.smul_mul, Matrix.adjugate_mul,
    smul_smul, inv_mul_cancel₀ hdet, one_smul]

#print axioms rationalInverse_presentedGram_certificate
end Nightfall.FiniteClassification
