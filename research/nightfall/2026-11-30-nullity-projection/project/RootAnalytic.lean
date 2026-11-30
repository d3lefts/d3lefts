import Consequences

namespace Nightfall.BinaryCharacterV1
open Finset Polynomial
open scoped BigOperators
noncomputable section

/-- Exact classical endpoint derivative bound at one. Uses the pinned
Mathlib Chebyshev extremal theorem, not a new analytic axiom. -/
theorem derivative_at_one_unit (P : ℝ[X]) (d : ℕ)
    (hd : P.degree≤d)
    (hb : ∀ x∈Set.Icc (-1:ℝ) 1, |P.eval x|≤1) :
    |P.derivative.eval 1|≤(d:ℝ)^2 := by
  have hp := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n:=d) (k:=1) (P:=P) (x:=1) (by norm_num) hd hb
  have hm := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n:=d) (k:=1) (P:=-P) (x:=1) (by norm_num)
    (by simpa using hd) (by intro x hx; simpa using hb x hx)
  have hc : (Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)).eval 1=(d:ℝ)^2 := by
    rw [Polynomial.Chebyshev.T_derivative_eq_U,Polynomial.eval_mul,
      Polynomial.Chebyshev.U_eval_one]
    simp
    <;> ring
  simp only [Function.iterate_one,Polynomial.derivative_neg,Polynomial.eval_neg,hc] at hp hm
  exact abs_le.mpr ⟨by linarith,hp⟩

/-- The scaled two endpoint estimates in the [0,1] interval argument. -/
theorem derivative_at_zero_unit (P : ℝ[X]) (d : ℕ)
    (hd : P.degree≤d)
    (hb : ∀ x∈Set.Icc (0:ℝ) 1, |P.eval x|≤1) :
    |P.derivative.eval 0|≤2*(d:ℝ)^2 := by
  let Q : ℝ[X] := C (1/2:ℝ)-C (1/2:ℝ)*X
  let R := P.comp Q
  have hq : Q.natDegree≤1 := by
    unfold Q
    compute_degree
  have hr : R.degree≤d := by
    apply (Polynomial.degree_le_iff_natDegree_le).2
    have hp := (Polynomial.degree_le_iff_natDegree_le).1 hd
    exact (Polynomial.natDegree_comp_le).trans (by
      simpa using Nat.mul_le_mul hp hq)
  have hR : ∀ x∈Set.Icc (-1:ℝ) 1, |R.eval x|≤1 := by
    intro x hx
    rw [show R=P.comp Q from rfl,Polynomial.eval_comp]
    apply hb
    change (Q.eval x)∈Set.Icc (0:ℝ) 1
    simp only [Q,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have h := derivative_at_one_unit R d hr hR
  have he : R.derivative.eval 1 = -(1/2:ℝ)*P.derivative.eval 0 := by
    simp [R,Q,Polynomial.derivative_comp]
    <;> ring
  rw [he,abs_mul] at h
  norm_num at h
  linarith

/-- The numerical inequality in the hypercontractive induction, writing
the degree as k+1. The Boolean-coordinate induction itself remains to be
connected to this lemma. -/
theorem fourth_moment_step (k : ℕ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    (9:ℝ)^(k+1)*a^2 + 6*(3:ℝ)^(2*k+1)*a*b + (9:ℝ)^k*b^2
      ≤ (9:ℝ)^(k+1)*(a+b)^2 := by
  have he : (3:ℝ)^(2*k+1)=3*(9:ℝ)^k := by
    rw [pow_add,pow_mul]
    norm_num
    <;> ring
  rw [he,pow_succ]
  have h : 0≤(9:ℝ)^k*b^2 := by positivity
  nlinarith

/-- The last step in the scalar L1/L2 interpolation. If the two
Cauchy-Schwarz applications have supplied the displayed cubic bound
and the fourth moment cap, this gives the exact 3^k multiplier. -/
theorem fourth_to_root (k : ℕ) (l1 l2sq l4 : ℝ)
    (h1 : 0≤l1) (h2 : 0≤l2sq)
    (hcs : l2sq^3≤l1^2*l4) (h4 : l4≤(9:ℝ)^k*l2sq^2) :
    Real.sqrt l2sq≤(3:ℝ)^k*l1 := by
  by_cases hz : l2sq=0
  · simp [hz]; positivity
  have hpos : 0<l2sq := lt_of_le_of_ne h2 (Ne.symm hz)
  have h := hcs.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
  have h' : l2sq≤l1^2*(9:ℝ)^k := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<l2sq^2)
    convert h using 1 <;> ring
  have hpow : ((3:ℝ)^k)^2=(9:ℝ)^k := by
    rw [← pow_mul,pow_mul]
    norm_num
  have hs := Real.sq_sqrt h2
  have hn : 0≤(3:ℝ)^k*l1 := by positivity
  nlinarith [Real.sqrt_nonneg l2sq, hpow]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Sum composition in Lemma 5.1. The hypotheses are exactly the
remaining degree-d L1 influence and derivative moment bounds;
this is not asserted as the unconditional root-influence theorem. -/
theorem root_budget_from_derivatives (p : Poly I ℝ) (d : ℕ) (B : ℝ)
    (l1 : I → ℝ)
    (hl1 : (∑ i,l1 i)≤2*(d:ℝ)^2*B)
    (hroot : ∀ i,rootInfluence p i≤(3:ℝ)^(d-1)*l1 i) :
    (∑ i,rootInfluence p i)≤D d*B := by
  calc
    _ ≤ ∑ i,(3:ℝ)^(d-1)*l1 i := Finset.sum_le_sum (fun i _ => hroot i)
    _ = (3:ℝ)^(d-1)*∑ i,l1 i := by rw [Finset.mul_sum]
    _ ≤ (3:ℝ)^(d-1)*(2*(d:ℝ)^2*B) := mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ = _ := by unfold D; ring

end
end Nightfall.BinaryCharacterV1
