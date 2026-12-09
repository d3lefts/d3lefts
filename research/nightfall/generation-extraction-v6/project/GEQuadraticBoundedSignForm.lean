import GEQuadraticCubeBox

namespace Nightfall.GEv6.QuadraticTransfer
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def symmetricPart (M : Matrix I I ℝ) : Matrix I I ℝ :=
  fun i j => (M i j+M j i)/2

def offDiagonalPart (M : Matrix I I ℝ) : Matrix I I ℝ :=
  fun i j => if i=j then 0 else M i j

def singleDiagonal (i0 : I) (c : ℝ) : Matrix I I ℝ :=
  fun i j => if i=i0 ∧ j=i0 then c else 0

theorem qbilin_add_matrix (M N : Matrix I I ℝ) (x y : I → ℝ) :
    qbilin (fun i j => M i j+N i j) x y = qbilin M x y+qbilin N x y := by
  simp only [qbilin,add_mul,Finset.sum_add_distrib]

theorem qbilin_transpose_on_diagonal (M : Matrix I I ℝ) (x : I → ℝ) :
    qbilin (fun i j => M j i) x x = qbilin M x x := by
  unfold qbilin
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem symmetricPart_same_form (M : Matrix I I ℝ) (x : I → ℝ) :
    qbilin (symmetricPart M) x x = qbilin M x x := by
  have he : qbilin (symmetricPart M) x x =
      (qbilin M x x+qbilin (fun i j => M j i) x x)/2 := by
    unfold qbilin symmetricPart
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he,qbilin_transpose_on_diagonal]
  ring

theorem qbilin_singleDiagonal (i0 : I) (c : ℝ) (x y : I → ℝ) :
    qbilin (singleDiagonal i0 c) x y = c*x i0*y i0 := by
  unfold qbilin singleDiagonal
  simp_rw [ite_and,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp [Finset.sum_ite_eq',mem_univ]

theorem qbilin_offDiagonal (M : Matrix I I ℝ) (x : I → ℝ) :
    qbilin M x x = qbilin (offDiagonalPart M) x x+∑ i,M i i*x i^2 := by
  unfold qbilin offDiagonalPart
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : (∑ j, (if i=j then M i j*x i*x j else 0)) = M i i*x i^2 := by
    rw [Finset.sum_eq_single i]
    · simp [pow_two,mul_assoc]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [← he,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : i=j <;> simp [hj]

/-- Concentrating the trace on the free identity index preserves every
sign input. The resulting bilinear sign norm is at most three. -/
theorem sign_form_bounded_bilinear_representative (M : Matrix I I ℝ) (i0 : I)
    (hM : ∀ x : I → ℝ, (∀ i,x i=1 ∨ x i = -1) → |qbilin M x x| ≤ 1) :
    ∃ W : Matrix I I ℝ, (∀ i j,W i j=W j i) ∧
      (∀ x : I → ℝ, (∀ i,x i=1 ∨ x i = -1) → qbilin W x x=qbilin M x x) ∧
      ∀ x y : I → ℝ, (∀ i,x i=1 ∨ x i = -1) →
        (∀ i,y i=1 ∨ y i = -1) → |qbilin W x y| ≤ 3 := by
  let N := symmetricPart M
  let Q := offDiagonalPart N
  let b := ∑ i,N i i
  let W : Matrix I I ℝ := fun i j => Q i j+singleDiagonal i0 b i j
  have hb (x : I → ℝ) (hx : ∀ i,x i=1 ∨ x i = -1) :
      qbilin M x x = b+qbilin Q x x := by
    rw [← symmetricPart_same_form M x]
    change qbilin N x x = _
    rw [qbilin_offDiagonal]
    have hs (i : I) : x i^2=1 := by rcases hx i with h | h <;> rw [h] <;> norm_num
    simp only [hs,mul_one,b,Q]
    ring
  have hQ (i j : I) : Q i j=Q j i := by
    by_cases h : i=j
    · subst j; rfl
    · simp [Q,offDiagonalPart,h,Ne.symm h,N,symmetricPart,add_comm]
  have hQ0 (i : I) : Q i i=0 := by simp [Q,offDiagonalPart]
  have hbox := zero_diagonal_cube_bound_extends Q hQ0 b 1 (fun x hx => by
    rw [← hb x hx]; exact hM x hx)
  have hb1 : |b|≤1 := by simpa [qbilin] using hbox (fun _ => 0) (by simp)
  refine ⟨W,?_,?_,?_⟩
  · intro i j
    dsimp [W]
    rw [hQ i j]
    by_cases hi : i=i0 <;> by_cases hj : j=i0 <;> simp [singleDiagonal,hi,hj]
  · intro x hx
    have hh : x i0*x i0=1 := by rcases hx i0 with h | h <;> rw [h] <;> norm_num
    change qbilin (fun i j => Q i j+singleDiagonal i0 b i j) x x = _
    rw [qbilin_add_matrix,qbilin_singleDiagonal,hb x hx, mul_assoc,hh,mul_one,add_comm]
  · intro x y hx hy
    have hx1 (i : I) : |x i| ≤ 1 := by rcases hx i with h | h <;> rw [h] <;> norm_num
    have hy1 (i : I) : |y i| ≤ 1 := by rcases hy i with h | h <;> rw [h] <;> norm_num
    have havg (i : I) : |(x i+y i)/2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hx1 i)).1,(abs_le.mp (hx1 i)).2,
        (abs_le.mp (hy1 i)).1,(abs_le.mp (hy1 i)).2]
    have hdiff (i : I) : |(x i-y i)/2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hx1 i)).1,(abs_le.mp (hx1 i)).2,
        (abs_le.mp (hy1 i)).1,(abs_le.mp (hy1 i)).2]
    have hQxy : |qbilin Q x y| ≤ 2 := by
      rw [← qbilin_polarization Q hQ x y,abs_le]
      have hplus := abs_le.mp (hbox _ havg)
      have hminus := abs_le.mp (hbox _ hdiff)
      constructor <;> linarith [hplus.1,hplus.2,hminus.1,hminus.2]
    have hd : |b*x i0*y i0| ≤ 1 := by
      rcases hx i0 with h | h <;> rcases hy i0 with hh | hh <;>
        simp [h,hh,hb1]
    change |qbilin (fun i j => Q i j+singleDiagonal i0 b i j) x y| ≤ _
    rw [qbilin_add_matrix,qbilin_singleDiagonal]
    exact (abs_add_le _ _).trans (by linarith)

end
end Nightfall.GEv6.QuadraticTransfer
