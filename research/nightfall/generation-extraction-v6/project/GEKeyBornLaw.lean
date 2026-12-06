import GEKeyBornMoments
import GEKeyJointLaw
import GEFaithfulTensorCopies

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped ComplexOrder Kronecker
noncomputable section

variable {I J : Type*} {K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Fintype K] [DecidableEq K]

theorem joint_trace_add_left (ρ : Matrix (I × J) (I × J) ℂ)
    (E G : Matrix I I ℂ) (F : Matrix J J ℂ) :
    jointTrace ρ (E + G) F = jointTrace ρ E F + jointTrace ρ G F := by
  have h : (E + G) ⊗ₖ F = E ⊗ₖ F + G ⊗ₖ F := by
    ext i j
    simp only [Matrix.kronecker_apply, Matrix.kroneckerMap_apply, Matrix.add_apply, add_mul]
  simp only [jointTrace, h, Matrix.mul_add, Matrix.trace_add]

theorem joint_trace_add_right (ρ : Matrix (I × J) (I × J) ℂ)
    (E : Matrix I I ℂ) (F G : Matrix J J ℂ) :
    jointTrace ρ E (F + G) = jointTrace ρ E F + jointTrace ρ E G := by
  have h : E ⊗ₖ (F + G) = E ⊗ₖ F + E ⊗ₖ G := by
    ext i j
    simp only [Matrix.kronecker_apply, Matrix.kroneckerMap_apply, Matrix.add_apply, mul_add]
  simp only [jointTrace, h, Matrix.mul_add, Matrix.trace_add]

theorem joint_trace_sum_left (ρ : Matrix (I × J) (I × J) ℂ) (S : Finset K)
    (E : K → Matrix I I ℂ) (F : Matrix J J ℂ) :
    jointTrace ρ (∑ x ∈ S, E x) F = ∑ x ∈ S, jointTrace ρ (E x) F := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [jointTrace]
  | @insert x S hx ih => simp [Finset.sum_insert hx, joint_trace_add_left, ih]

theorem joint_trace_sum_right (ρ : Matrix (I × J) (I × J) ℂ) (S : Finset K)
    (E : Matrix I I ℂ) (F : K → Matrix J J ℂ) :
    jointTrace ρ E (∑ x ∈ S, F x) = ∑ x ∈ S, jointTrace ρ E (F x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [jointTrace]
  | @insert x S hx ih => simp [Finset.sum_insert hx, joint_trace_add_right, ih]

/-- Joint law of the two keys after local POVMs with outcomes labelled by keys. -/
def bornKeyLaw (ρ : Matrix (I × J) (I × J) ℂ)
    (E : K → Matrix I I ℂ) (F : K → Matrix J J ℂ) (z : K × K) : ℝ :=
  (jointTrace ρ (E z.1) (F z.2)).re

theorem born_key_law_nonnegative (ρ : Matrix (I × J) (I × J) ℂ)
    (hρ : ρ.PosDef) (E : K → Matrix I I ℂ) (F : K → Matrix J J ℂ)
    (hE : ∀ k, (E k).PosSemidef) (hF : ∀ k, (F k).PosSemidef) (z : K × K) :
    0 ≤ bornKeyLaw ρ E F z := by
  by_cases e : E z.1 = 0
  · simp [bornKeyLaw, jointTrace, e]
  by_cases f : F z.2 = 0
  · simp [bornKeyLaw, jointTrace, f]
  exact (RCLike.re_eq_complex_re ▸ (RCLike.nonneg_iff.mp
    (outcome_positive hρ (hE z.1) (hF z.2) e f).le).1)

theorem born_key_law_normalized (ρ : Matrix (I × J) (I × J) ℂ)
    (ht : ρ.trace = 1) (E : K → Matrix I I ℂ) (F : K → Matrix J J ℂ)
    (hE : ∑ k, E k = 1) (hF : ∑ k, F k = 1) :
    ∑ z, bornKeyLaw ρ E F z = 1 := by
  have hc : ∑ z : K × K, jointTrace ρ (E z.1) (F z.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← joint_trace_sum_right, hF, ← joint_trace_sum_left, hE, joint_trace_one, ht]
  simpa [bornKeyLaw, map_sum] using congrArg Complex.reCLM hc

theorem born_event_cell_eq (ρ : Matrix (I × J) (I × J) ℂ)
    (E : K → Matrix I I ℂ) (F : K → Matrix J J ℂ) (S : Finset K)
    (a b : Bool) :
    eventCell (bornKeyLaw ρ E F) S a b =
      (jointTrace ρ (∑ k, if decide (k ∈ S) = a then E k else 0)
        (∑ k, if decide (k ∈ S) = b then F k else 0)).re := by
  classical
  rw [joint_trace_sum_left]
  simp only [joint_trace_sum_right]
  change eventCell (bornKeyLaw ρ E F) S a b = Complex.reCLM _
  simp only [map_sum]
  unfold eventCell
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  by_cases hx : decide (x ∈ S) = a <;> by_cases hy : decide (y ∈ S) = b <;>
    simp [bornKeyLaw, hx, hy, jointTrace]
end
end Nightfall.GEv6.FullRank
