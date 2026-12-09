import GEQuadraticBilinearBridge

namespace Nightfall.GEv6.QuadraticTransfer
open Finset
noncomputable section
variable {I : Type} [Fintype I]

/-- The extra index is the free identity phase, not a paid input coordinate. -/
def homogeneousMatrix (b : ℝ) (a : I → ℝ) (Q : Matrix I I ℝ) : Matrix (Option I) (Option I) ℝ :=
  fun i j => match i,j with
  | none, none => b
  | none, some j => a j/2
  | some i, none => a i/2
  | some i, some j => Q i j

theorem homogeneous_matrix_symmetric
    (b : ℝ) (a : I → ℝ) (Q : Matrix I I ℝ) (hQ : ∀ i j,Q i j=Q j i) :
    ∀ i j, homogeneousMatrix b a Q i j = homogeneousMatrix b a Q j i := by
  intro i j
  cases i <;> cases j <;> simp [homogeneousMatrix,hQ]

theorem homogeneous_matrix_eval
    (b : ℝ) (a : I → ℝ) (Q : Matrix I I ℝ) (x : Option I → ℝ) :
    qbilin (homogeneousMatrix b a Q) x x =
      b*(x none)^2 + x none*(∑ i,a i*x (some i)) +
        qbilin Q (fun i => x (some i)) (fun i => x (some i)) := by
  unfold qbilin
  simp only [Fintype.sum_option,homogeneousMatrix,Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  have hlin (i : I) :
      a i/2*x none*x (some i) + a i/2*x (some i)*x none = x none*(a i*x (some i)) := by ring
  have h := Finset.sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => hlin i)
  rw [Finset.sum_add_distrib] at h
  linarith

/-- All extended sign inputs correspond to real input signs by multiplying
each input sign with the identity coordinate. This is needed because the
Grothendieck bound quantifies over every extended sign configuration. -/
theorem homogeneous_sign_bound
    (b : ℝ) (a : I → ℝ) (Q : Matrix I I ℝ)
    (h : ∀ y : I → ℝ, (∀ i,y i^2=1) →
      |b+(∑ i,a i*y i)+qbilin Q y y| ≤ 1)
    (x : Option I → ℝ) (hx : ∀ i,x i^2=1) :
    |qbilin (homogeneousMatrix b a Q) x x| ≤ 1 := by
  let y := fun i => x none*x (some i)
  have hy (i : I) : y i^2=1 := by
    dsimp [y]
    rw [mul_pow,hx,hx,mul_one]
  have hl : (∑ i,a i*y i) = x none*(∑ i,a i*x (some i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [y]; ring
  have hq : qbilin Q y y = qbilin Q (fun i => x (some i)) (fun i => x (some i)) := by
    unfold qbilin
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (x none)^2*(Q i j*x (some i)*x (some j)) := by dsimp [y]; ring
      _ = _ := by rw [hx,one_mul]
  rw [homogeneous_matrix_eval,hx,mul_one,← hl,← hq]
  exact h y hy

end
end Nightfall.GEv6.QuadraticTransfer
