import GEQuadraticBoundedSignForm
import GEQuadraticCubeDegree

namespace Nightfall.GEv6.HeatBath
open Finset Nightfall.GEv6.QuadraticTransfer Nightfall.ProductSpace.RowBound
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def halfQuadratic (c : ℝ) (a : I → ℝ) (H : Matrix I I ℝ) (x : I → ℝ) : ℝ :=
  c+(∑ i,a i*x i)+qbilin H x x/2

theorem degree_two_symmetric_zero_diagonal (f : (I → Bool) → ℝ)
    (hf : HasProdDegreeLE f 2) :
    ∃ (c : ℝ) (a : I → ℝ) (H : Matrix I I ℝ),
      (∀ i j,H i j=H j i) ∧ (∀ i,H i i=0) ∧
      ∀ x,f x=halfQuadratic c a H (fun i => boolSign (x i)) := by
  obtain ⟨b,a,Q,hQ⟩ := product_degree_two_has_cube_quadratic f hf
  let S := symmetricPart Q
  let D := offDiagonalPart S
  let H : Matrix I I ℝ := fun i j => 2*D i j
  have hs (i j : I) : S i j=S j i := by unfold S symmetricPart; ring
  have hd (i j : I) : D i j=D j i := by
    by_cases h : i=j
    · subst j; rfl
    · simp [D,offDiagonalPart,h,Ne.symm h,hs]
  refine ⟨b+∑ i,S i i,a,H,fun i j => by simp [H,hd],
    fun i => by simp [H,D,offDiagonalPart],?_⟩
  intro x
  let z := fun i => boolSign (x i)
  have hz (i : I) : z i ^ 2=1 := boolSign_sq (x i)
  have hh : qbilin H z z=2*qbilin D z z := by
    simp only [qbilin,H,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  change f x=halfQuadratic (b+∑ i,S i i) a H z
  rw [hQ x]
  change b+(∑ i,a i*z i)+qbilin Q z z=_
  rw [← symmetricPart_same_form Q z,qbilin_offDiagonal,halfQuadratic,hh]
  change b+_+(qbilin D z z+∑ i,S i i*z i^2)=_
  simp only [hz,mul_one]
  ring

private theorem qbilin_add_left_vec (H : Matrix I I ℝ) (u v w : I → ℝ) :
    qbilin H (fun i => u i+v i) w=qbilin H u w+qbilin H v w := by
  simp only [qbilin,mul_add,add_mul,Finset.sum_add_distrib]

private theorem qbilin_add_right_vec (H : Matrix I I ℝ) (u v w : I → ℝ) :
    qbilin H u (fun i => v i+w i)=qbilin H u v+qbilin H u w := by
  simp only [qbilin,mul_add,Finset.sum_add_distrib]

/-- Re-centering changes the linear coefficient by H times the true
bias, without assuming independent coordinates. -/
theorem half_quadratic_recenter (c : ℝ) (a : I → ℝ) (H : Matrix I I ℝ)
    (hH : ∀ i j,H i j=H j i) (m y : I → ℝ) :
    halfQuadratic c a H (fun i => y i+m i) =
      halfQuadratic (halfQuadratic c a H m) (fun i => a i+∑ j,H i j*m j) H y := by
  unfold halfQuadratic
  rw [qbilin_add_left_vec,qbilin_add_right_vec,qbilin_add_right_vec,qbilin_swap H hH y m]
  have h1 : (∑ i,a i*(y i+m i)) = (∑ i,a i*y i)+(∑ i,a i*m i) := by
    simp only [mul_add,Finset.sum_add_distrib]
  have h2 : (∑ i,(a i+∑ j,H i j*m j)*y i) =
      (∑ i,a i*y i)+qbilin H y m := by
    simp only [add_mul,Finset.sum_add_distrib,qbilin]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  rw [h1,h2]
  ring

end
end Nightfall.GEv6.HeatBath
