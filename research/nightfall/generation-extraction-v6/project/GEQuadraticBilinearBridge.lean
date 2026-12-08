import Mathlib

namespace Nightfall.GEv6.QuadraticTransfer
open Finset
noncomputable section
variable {I : Type} [Fintype I]

def qbilin (M : Matrix I I ℝ) (x y : I → ℝ) : ℝ :=
  ∑ i,∑ j, M i j * x i * y j

theorem qbilin_swap (M : Matrix I I ℝ) (hM : ∀ i j, M i j = M j i) (x y : I → ℝ) :
    qbilin M y x = qbilin M x y := by
  unfold qbilin
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hM j i]
  ring

theorem qbilin_polarization (M : Matrix I I ℝ) (hM : ∀ i j, M i j = M j i) (x y : I → ℝ) :
    qbilin M (fun i => (x i+y i)/2) (fun i => (x i+y i)/2) -
      qbilin M (fun i => (x i-y i)/2) (fun i => (x i-y i)/2) = qbilin M x y := by
  have hh : qbilin M (fun i => (x i+y i)/2) (fun i => (x i+y i)/2) -
      qbilin M (fun i => (x i-y i)/2) (fun i => (x i-y i)/2) =
      (qbilin M x y + qbilin M y x)/2 := by
    unfold qbilin
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hh, qbilin_swap M hM x y]
  ring

/-- The polarization bridge to the sign-bilinear Grothendieck endpoint:
a box bound for the diagonal quadratic form costs only a factor two. -/
theorem quadratic_bilinear_box_bound (M : Matrix I I ℝ) (hM : ∀ i j, M i j = M j i)
    (B : ℝ) (hbox : ∀ z : I → ℝ, (∀ i, |z i| ≤ 1) → |qbilin M z z| ≤ B)
    (x y : I → ℝ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    |qbilin M x y| ≤ 2*B := by
  have havg (i : I) : |(x i+y i)/2| ≤ 1 := by
    rw [abs_le]
    have hxi := abs_le.mp (hx i)
    have hyi := abs_le.mp (hy i)
    constructor <;> linarith [hxi.1,hxi.2,hyi.1,hyi.2]
  have hdiff (i : I) : |(x i-y i)/2| ≤ 1 := by
    rw [abs_le]
    have hxi := abs_le.mp (hx i)
    have hyi := abs_le.mp (hy i)
    constructor <;> linarith [hxi.1,hxi.2,hyi.1,hyi.2]
  have ha := abs_le.mp (hbox _ havg)
  have hb := abs_le.mp (hbox _ hdiff)
  rw [← qbilin_polarization M hM x y, abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

end
end Nightfall.GEv6.QuadraticTransfer
