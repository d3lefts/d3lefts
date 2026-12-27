import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators

open scoped BigOperators
namespace Nightfall.FiniteClassification

/-- Integer exponent matrices, expressed additively. In particular,
take G = Additive Kˣ to obtain true torus monomial substitutions. -/
def intMatrixAct {I J G : Type*} [Fintype I] [AddCommGroup G]
    (A : Matrix J I ℤ) (x : I → G) : J → G :=
  fun j => ∑ i : I, A j i • x i

theorem intMatrixAct_mul {I J L G : Type*} [Fintype I] [Fintype J] [AddCommGroup G]
    (A : Matrix L J ℤ) (B : Matrix J I ℤ) (x : I → G) :
    intMatrixAct (A*B) x = intMatrixAct A (intMatrixAct B x) := by
  funext l
  simp only [intMatrixAct, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_zsmul]
  rw [Finset.sum_comm]

theorem intMatrixAct_one {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]
    (x : I → G) : intMatrixAct (1 : Matrix I I ℤ) x = x := by
  funext i
  simp [intMatrixAct, Matrix.one_apply, ite_smul]

/-- A checked integer matrix equivalence transports the complete binomial
system and every Laurent exclusion. If U*A*V is diagonal this is the
algebraic bridge to the finite diagonal witness theorem. -/
theorem torus_matrix_transport_iff {I J L G : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [AddCommGroup G]
    (A : Matrix J I ℤ) (E : Matrix L I ℤ) (b : J → G) (c : L → G)
    (U Ui : Matrix J J ℤ) (V Vi : Matrix I I ℤ)
    (hU : Ui*U = 1) (hV : V*Vi = 1) :
    (∃ x : I → G, intMatrixAct A x = b ∧ ∀ l, intMatrixAct E x l ≠ c l) ↔
    (∃ y : I → G, intMatrixAct ((U*A)*V) y = intMatrixAct U b ∧
       ∀ l, intMatrixAct (E*V) y l ≠ c l) := by
  constructor
  · rintro ⟨x,hA,hEx⟩
    have hv : intMatrixAct V (intMatrixAct Vi x) = x := by
      rw [← intMatrixAct_mul,hV,intMatrixAct_one]
    refine ⟨intMatrixAct Vi x, ?_, ?_⟩
    · rw [intMatrixAct_mul,hv,intMatrixAct_mul,hA]
    · intro l
      rw [intMatrixAct_mul,hv]
      exact hEx l
  · rintro ⟨y,hy,hEy⟩
    refine ⟨intMatrixAct V y, ?_, ?_⟩
    · have h := congrArg (intMatrixAct Ui) hy
      rw [intMatrixAct_mul, intMatrixAct_mul, ← intMatrixAct_mul Ui U,
        ← intMatrixAct_mul Ui U, hU, intMatrixAct_one, intMatrixAct_one] at h
      exact h
    · intro l hh
      exact hEy l (by simpa only [intMatrixAct_mul] using hh)

#print axioms torus_matrix_transport_iff
end Nightfall.FiniteClassification
