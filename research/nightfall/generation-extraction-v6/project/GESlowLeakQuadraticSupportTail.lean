import Mathlib

namespace Nightfall.GEv6.HeatBath
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def droppedLinear (U : Finset I) (A : I → ℝ) (i : I) : ℝ :=
  if i ∈ U then 0 else A i

def droppedMatrix (U : Finset I) (H : I → I → ℝ) (i j : I) : ℝ :=
  if i ∈ U ∧ j ∈ U then 0 else H i j

private theorem outside_sum (U : Finset I) (f : I → ℝ) :
    (∑ i,if i ∈ U then 0 else f i)=(∑ i ∈ univ \ U,f i) := by
  rw [show univ \ U = univ.filter (fun i => i ∉ U) by ext i; simp,Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U <;> simp [hi]

theorem dropped_linear_energy (U : Finset I) (A : I → ℝ) :
    (∑ i,(droppedLinear U A i)^2)=(∑ i ∈ univ \ U,(A i)^2) := by
  rw [← outside_sum U (fun i => (A i)^2)]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U <;> simp [droppedLinear,hi]

theorem dropped_matrix_energy (U : Finset I) (H : I → I → ℝ)
    (hH : ∀ i j,H i j=H j i) :
    (∑ i,∑ j,(droppedMatrix U H i j)^2)≤2*(∑ i ∈ univ \ U,∑ j,(H i j)^2) := by
  let z := fun i j => if i ∈ U then 0 else (H i j)^2
  have hsum : (∑ i,∑ j,z i j)=(∑ i ∈ univ \ U,∑ j,(H i j)^2) := by
    rw [← outside_sum U (fun i => ∑ j,(H i j)^2)]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ U <;> simp [z,hi]
  calc
    _ ≤ ∑ i,∑ j,(z i j+z j i) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      have hh := hH j i
      by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
        simp [droppedMatrix,z,hi,hj,hh,sq_nonneg (H i j)] <;>
        linarith [sq_nonneg (H i j)]
    _ = 2*(∑ i,∑ j,z i j) := by
      simp only [Finset.sum_add_distrib]
      rw [show (∑ i,∑ j,z j i)=(∑ i,∑ j,z i j) from Finset.sum_comm]
      ring
    _ = _ := by rw [hsum]

end
end Nightfall.GEv6.HeatBath
