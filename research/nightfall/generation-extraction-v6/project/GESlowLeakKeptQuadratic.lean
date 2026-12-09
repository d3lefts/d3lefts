import GEQuadraticBilinearBridge

namespace Nightfall.GEv6.HeatBath
open Finset Nightfall.GEv6.QuadraticTransfer
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def keepCoordinates (U : Finset I) (a : I → ℝ) (i : I) : ℝ :=
  if i ∈ U then a i else 0

def keepMatrix (U : Finset I) (H : Matrix I I ℝ) (i j : I) : ℝ :=
  if i ∈ U ∧ j ∈ U then H i j else 0

def keptQuadratic (U : Finset I) (c : ℝ) (a : I → ℝ) (H : Matrix I I ℝ) (v : I → ℝ) : ℝ :=
  c+(∑ i,keepCoordinates U a i*v i)+qbilin (keepMatrix U H) v v/2

/-- The kept estimate depends only on the coordinates it pays to read. -/
theorem kept_quadratic_supported (U : Finset I) (c : ℝ) (a : I → ℝ)
    (H : Matrix I I ℝ) (v w : I → ℝ) (h : ∀ i∈U,v i=w i) :
    keptQuadratic U c a H v=keptQuadratic U c a H w := by
  have hlin : (∑ i,keepCoordinates U a i*v i)=(∑ i,keepCoordinates U a i*w i) := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i∈U <;> simp [keepCoordinates,hi,h i]
  have hquad : qbilin (keepMatrix U H) v v=qbilin (keepMatrix U H) w w := by
    unfold qbilin
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hi : i∈U <;> by_cases hj : j∈U <;> simp [keepMatrix,hi,hj,h i,h j]
  simp only [keptQuadratic,hlin,hquad]

/-- Subtracting the kept estimate leaves exactly the omitted coefficients,
with no probabilistic independence condition. -/
theorem kept_quadratic_remainder (U : Finset I) (c : ℝ) (a : I → ℝ)
    (H : Matrix I I ℝ) (v : I → ℝ) :
    (c+(∑ i,a i*v i)+qbilin H v v/2)-keptQuadratic U c a H v =
    (∑ i,(if i∈U then 0 else a i)*v i)+
      qbilin (fun i j => if i∈U ∧ j∈U then 0 else H i j) v v/2 := by
  have hlin : (∑ i,a i*v i)-(∑ i,keepCoordinates U a i*v i) =
      (∑ i,(if i∈U then 0 else a i)*v i) := by
    rw [← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i∈U <;> simp [keepCoordinates,hi]
  have hquad : qbilin H v v - qbilin (keepMatrix U H) v v =
      qbilin (fun i j => if i∈U ∧ j∈U then 0 else H i j) v v := by
    unfold qbilin
    rw [← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : i∈U ∧ j∈U <;> simp [keepMatrix,h]
  unfold keptQuadratic
  linarith

end
end Nightfall.GEv6.HeatBath
