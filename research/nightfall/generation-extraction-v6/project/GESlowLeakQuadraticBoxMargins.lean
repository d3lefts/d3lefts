import GEQuadraticCubeBox

namespace Nightfall.GEv6.HeatBath
open Finset Nightfall.GEv6.QuadraticTransfer
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def linearBoxForm (a x : I → ℝ) : ℝ := ∑ i,a i*x i

def staticBoxQuad (c : ℝ) (a : I → ℝ) (H : Matrix I I ℝ) (x : I → ℝ) : ℝ :=
  c + linearBoxForm a x + qbilin H x x/2

private theorem linear_box_neg (a x : I → ℝ) :
    linearBoxForm a (fun i => -x i) = -linearBoxForm a x := by
  simp [linearBoxForm,mul_neg]

private theorem quadratic_box_neg (H : Matrix I I ℝ) (x : I → ℝ) :
    qbilin H (fun i => -x i) (fun i => -x i) = qbilin H x x := by
  unfold qbilin
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

private theorem half_qbilin (H : Matrix I I ℝ) (x y : I → ℝ) :
    qbilin (fun i j => H i j/2) x y = qbilin H x y/2 := by
  unfold qbilin
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro j _
  ring

private theorem neg_sign_valid (x : I → ℝ) (h : ∀ i,x i=1 ∨ x i = -1) (i : I) :
    -x i=1 ∨ -x i = -1 := by rcases h i with z|z <;> simp [z]

theorem static_linear_coefficients_l1 (c : ℝ) (a : I → ℝ) (H : Matrix I I ℝ) (B : ℝ)
    (hb : ∀ x : I → ℝ, (∀ i,x i=1 ∨ x i = -1) → |staticBoxQuad c a H x| ≤ B) :
    (∑ i,|a i|) ≤ B := by
  let s : I → ℝ := fun i => if 0≤a i then 1 else -1
  have hs (i : I) : s i=1 ∨ s i = -1 := by by_cases h : 0≤a i <;> simp [s,h]
  have hv : linearBoxForm a s=∑ i,|a i| := by
    unfold linearBoxForm
    apply sum_congr rfl
    intro i _
    by_cases h : 0≤a i
    · simp [s,h,abs_of_nonneg h]
    · simp [s,h,abs_of_neg (lt_of_not_ge h)]
  have h1 := (abs_le.mp (hb s hs)).2
  have h2 := (abs_le.mp (hb (fun i => -s i) (neg_sign_valid s hs))).1
  dsimp only [staticBoxQuad] at h1 h2
  rw [linear_box_neg,quadratic_box_neg] at h2
  rw [← hv]
  linarith

/-- The odd part is not charged to the bilinear term. The centered
linear coefficient shift uses the same exact signed-box bound. -/
theorem static_quadratic_bilinear_box (c : ℝ) (a : I → ℝ) (H : Matrix I I ℝ)
    (hs : ∀ i j,H i j=H j i) (hd : ∀ i,H i i=0) (B : ℝ)
    (hb : ∀ x : I → ℝ, (∀ i,x i=1 ∨ x i = -1) → |staticBoxQuad c a H x| ≤ B)
    (s t : I → ℝ) (hS : ∀ i,|s i|≤1) (hT : ∀ i,|t i|≤1) :
    |qbilin H s t| ≤ 4*B := by
  let M : Matrix I I ℝ := fun i j => H i j/2
  have hdiag (i : I) : M i i=0 := by simp [M,hd]
  have hsym (i j : I) : M i j=M j i := by unfold M; rw [hs i j]
  have hEven (x : I → ℝ) (hx : ∀ i,x i=1 ∨ x i = -1) : |c+qbilin M x x|≤B := by
    have h1 := abs_le.mp (hb x hx)
    have h2 := abs_le.mp (hb (fun i => -x i) (neg_sign_valid x hx))
    change |c+qbilin (fun i j => H i j/2) x x| ≤ B
    rw [half_qbilin,abs_le]
    simp only [staticBoxQuad,linear_box_neg,quadratic_box_neg] at h1 h2
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  have hExt := zero_diagonal_cube_bound_extends M hdiag c B hEven
  have hA (i : I) : |(s i+t i)/2|≤1 := by
    rw [abs_le]
    have hsi := abs_le.mp (hS i)
    have hti := abs_le.mp (hT i)
    constructor <;> linarith [hsi.1,hsi.2,hti.1,hti.2]
  have hD (i : I) : |(s i-t i)/2|≤1 := by
    rw [abs_le]
    have hsi := abs_le.mp (hS i)
    have hti := abs_le.mp (hT i)
    constructor <;> linarith [hsi.1,hsi.2,hti.1,hti.2]
  have h1 := abs_le.mp (hExt _ hA)
  have h2 := abs_le.mp (hExt _ hD)
  have hp := qbilin_polarization M hsym s t
  have hh : qbilin M s t=qbilin H s t/2 := half_qbilin H s t
  rw [hh] at hp
  rw [abs_le]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

theorem static_matrix_centering_l1 (c : ℝ) (a : I → ℝ) (H : Matrix I I ℝ)
    (hs : ∀ i j,H i j=H j i) (hd : ∀ i,H i i=0) (B : ℝ)
    (hb : ∀ x : I → ℝ, (∀ i,x i=1 ∨ x i = -1) → |staticBoxQuad c a H x| ≤ B)
    (m : I → ℝ) (hm : ∀ i,|m i|≤1) :
    (∑ i,|a i + (∑ j,H i j*m j)|) ≤ 5*B := by
  let d : I → ℝ := fun i => ∑ j,H i j*m j
  let s : I → ℝ := fun i => if 0≤d i then 1 else -1
  have hS (i : I) : |s i|≤1 := by by_cases h : 0≤d i <;> simp [s,h]
  have h := static_quadratic_bilinear_box c a H hs hd B hb s m hS hm
  have hv : qbilin H s m=∑ i,|d i| := by
    unfold qbilin
    apply sum_congr rfl
    intro i _
    have hi : (∑ j,H i j*s i*m j)=s i*d i := by
      unfold d
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    rw [hi]
    by_cases h : 0≤d i
    · simp [s,h,abs_of_nonneg h]
    · simp [s,h,abs_of_neg (lt_of_not_ge h)]
  rw [hv] at h
  calc
    _ ≤ ∑ i,(|a i|+|d i|) := sum_le_sum fun i _ => abs_add_le _ _
    _ = (∑ i,|a i|)+(∑ i,|d i|) := Finset.sum_add_distrib
    _ ≤ B+4*B := add_le_add (static_linear_coefficients_l1 c a H B hb)
      ((le_abs_self _).trans h)
    _ = _ := by ring

end
end Nightfall.GEv6.HeatBath
