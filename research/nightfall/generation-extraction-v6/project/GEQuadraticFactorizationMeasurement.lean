import GEQuadraticDiagonalPadding

namespace Nightfall.GEv6.QuadraticTransfer
open Finset
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]

/-- Finite Grothendieck factorization for a symmetric form only needs
one dominating diagonal, the mean of the two factorization measures. -/
theorem factorization_average_diagonal (M : Matrix I I ℝ) (C : ℝ) (hC : 0 ≤ C)
    (p q : I → ℝ) (hp : ∀ i,0 ≤ p i) (hq : ∀ i,0 ≤ q i)
    (hp1 : ∑ i,p i = 1) (hq1 : ∑ i,q i = 1)
    (hfac : ∀ x y : I → ℝ, |qbilin M x y| ≤
      C * Real.sqrt (∑ i,p i*(x i)^2) * Real.sqrt (∑ i,q i*(y i)^2)) :
    ∃ d : I → ℝ, (∀ i,0 ≤ d i) ∧ (∑ i,d i = C) ∧
      ∀ x : I → ℝ, |qbilin M x x| ≤ ∑ i,d i*(x i)^2 := by
  let d := fun i => C*((p i+q i)/2)
  refine ⟨d,fun i => mul_nonneg hC (div_nonneg (add_nonneg (hp i) (hq i)) (by norm_num)),?_,?_⟩
  · simp only [d]
    rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib,hp1,hq1]
    ring
  · intro x
    let A := ∑ i,p i*(x i)^2
    let B := ∑ i,q i*(x i)^2
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (sq_nonneg _)
    have hAM : Real.sqrt A * Real.sqrt B ≤ (A+B)/2 := by
      nlinarith [sq_nonneg (Real.sqrt A-Real.sqrt B), Real.sq_sqrt hA, Real.sq_sqrt hB]
    calc
      _ ≤ C*Real.sqrt A*Real.sqrt B := hfac x x
      _ = C*(Real.sqrt A*Real.sqrt B) := by ring
      _ ≤ C*((A+B)/2) := mul_le_mul_of_nonneg_left hAM hC
      _ = _ := by
        dsimp [A,B,d]
        rw [← Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

variable [DecidableEq I]

def realQueryEffect (W : Matrix I I ℝ) (positive : Bool) : Matrix I I ℝ :=
  fun i j => ((if i=j then (1:ℝ) else 0) + (if positive then W i j else -W i j))/2

theorem realQueryEffect_form (W : Matrix I I ℝ) (v : I → ℝ) (positive : Bool) :
    qbilin (realQueryEffect W positive) v v =
      ((∑ i,v i^2) + (if positive then qbilin W v v else -qbilin W v v))/2 := by
  classical
  have hd : (∑ i,∑ j, (if i=j then (1:ℝ) else 0)*v i*v j) = ∑ i,v i^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [pow_two]
    · intro j _ h
      simp [Ne.symm h]
    · simp
  cases positive <;> simp only [realQueryEffect,qbilin,Bool.false_eq_true,if_false,if_true]
  · rw [← hd,← Finset.sum_neg_distrib,← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [← hd,← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The two effects are positive, add to the identity, and read out the
contraction's bias on each unit vector. -/
theorem real_query_measurement (W : Matrix I I ℝ)
    (hc : ∀ v : I → ℝ, |qbilin W v v| ≤ ∑ i,v i^2) :
    (∀ b v, 0 ≤ qbilin (realQueryEffect W b) v v) ∧
    (∀ i j, realQueryEffect W true i j + realQueryEffect W false i j =
      (if i=j then (1:ℝ) else 0)) ∧
    (∀ v, (∑ i,v i^2)=1 →
      qbilin (realQueryEffect W true) v v - qbilin (realQueryEffect W false) v v =
        qbilin W v v) := by
  refine ⟨?_,?_,?_⟩
  · intro b v
    have h := abs_le.mp (hc v)
    rw [realQueryEffect_form]
    cases b <;> simp <;> linarith [h.1,h.2]
  · intro i j
    simp [realQueryEffect]
    ring
  · intro v hv
    simp only [realQueryEffect_form,if_true,Bool.false_eq_true,if_false]
    ring

end
end Nightfall.GEv6.QuadraticTransfer
