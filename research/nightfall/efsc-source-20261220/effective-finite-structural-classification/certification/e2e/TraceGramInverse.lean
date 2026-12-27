import TraceEnumeration
import Mathlib.Data.Matrix.Mul

open scoped BigOperators Matrix
open Algebra Module
namespace Nightfall.FiniteClassification

variable {K I : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
  [Fintype I] [DecidableEq I]

/-- Matrix stored by the certificate producer, in the input basis. -/
noncomputable def traceGram (b : Basis I ℚ K) : Matrix I I ℚ :=
  fun i j => trace ℚ K (b j * b i)

/-- Columns of the inverse are coordinates of the trace-dual basis. -/
noncomputable def traceGramInverse (b : Basis I ℚ K) : Matrix I I ℚ :=
  fun j k => b.repr (b.traceDual k) j

theorem traceGram_mul_inverse (b : Basis I ℚ K) :
    traceGram b * traceGramInverse b = 1 := by
  classical
  ext i k
  rw [Matrix.mul_apply]
  change (∑ j, trace ℚ K (b j * b i) * b.repr (b.traceDual k) j) = (1 : Matrix I I ℚ) i k
  rw [trace_gram_system, b.trace_traceDual_mul,Matrix.one_apply]

theorem traceGram_inverse_mul (b : Basis I ℚ K) :
    traceGramInverse b * traceGram b = 1 := by
  exact mul_eq_one_comm.mp (traceGram_mul_inverse b)

theorem traceGram_checked_inverse_eq (b : Basis I ℚ K) (M : Matrix I I ℚ)
    (h : M * traceGram b = 1) : M = traceGramInverse b := by
  calc
    M = M * 1 := (mul_one M).symm
    _ = M * (traceGram b * traceGramInverse b) := by rw [traceGram_mul_inverse]
    _ = traceGramInverse b := by rw [← mul_assoc,h,one_mul]

/-- The reconstructed field element agrees with the vector computed
by any accepted rational inverse of the exact trace Gram matrix. -/
theorem traceCandidate_repr_from_checked_inverse (b : Basis I ℚ K)
    (M : Matrix I I ℚ) (h : M * traceGram b = 1) (t : I → ℤ) :
    (fun i => b.repr (fromTrace b t) i) = M *ᵥ fun i => (t i : ℚ) := by
  rw [traceGram_checked_inverse_eq b M h]
  funext i
  change b.coord i (∑ j : I, (t j : ℚ) • b.traceDual j) = _
  simp only [map_sum,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,traceGramInverse]
  exact Finset.sum_congr rfl (fun j _ => mul_comm (t j : ℚ) (b.repr (b.traceDual j) i))

#print axioms traceGram_mul_inverse
#print axioms traceCandidate_repr_from_checked_inverse

/-- The traces used by the power-basis Gram implementation are the
traces of powers of its multiplication-by-generator matrix. -/
theorem traceGram_powerBasis_companion (pb : PowerBasis ℚ K) (i j : Fin pb.dim) :
    traceGram pb.basis i j =
      Matrix.trace ((Algebra.leftMulMatrix pb.basis pb.gen)^(j.val+i.val)) := by
  change trace ℚ K (pb.basis j * pb.basis i) = _
  rw [pb.basis_eq_pow,pb.basis_eq_pow,← pow_add,
    trace_eq_matrix_trace pb.basis, map_pow]

#print axioms traceGram_powerBasis_companion
end Nightfall.FiniteClassification
