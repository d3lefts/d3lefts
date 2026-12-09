import GEQuadraticKrivineRealization

namespace Nightfall.GEv6.HeatBath
open Finset Nightfall.GEv6.QuadraticTransfer
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def rowSquareNorm (H : Matrix I I ℝ) (i : I) : ℝ :=
  Real.sqrt (∑ j, (H i j)^2)

/-- The already checked finite Grothendieck bound controls the sum of all
Euclidean row norms directly. It is evaluated on normalized rows and
coordinate-basis vectors, not on any hypothetical observation law. -/
theorem matrix_row_l2_sum_le (H : Matrix I I ℝ) :
    (∑ i,rowSquareNorm H i) ≤
      PaperLib.Matrix.krivineConst * PaperLib.Matrix.signBilinearNorm H := by
  let R := rowSquareNorm H
  let u : I → I → ℝ := fun i j => H i j / R i
  let v : I → I → ℝ := fun j t => if t=j then 1 else 0
  have hR0 (i : I) : 0 ≤ R i := Real.sqrt_nonneg _
  have hRsq (i : I) : (R i)^2=(∑ j,(H i j)^2) :=
    Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg (H i j))
  have hu (i : I) : (∑ j, (u i j)^2) ≤ 1 := by
    simp only [u,div_pow,← Finset.sum_div,← hRsq i]
    by_cases h : R i=0
    · simp [h]
    · rw [div_self (pow_ne_zero _ h)]
  have hv (i : I) : (∑ j, (v i j)^2) ≤ 1 := by
    unfold v
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact (h (mem_univ i)).elim
  have hdot (i j : I) : (∑ t,u i t*v j t)=u i j := by
    unfold v
    rw [sum_eq_single j]
    · simp
    · intro t _ ht
      simp [ht]
    · intro h
      exact (h (mem_univ j)).elim
  have hrow (i : I) : (∑ j,H i j*u i j)=R i := by
    calc
      _ = (∑ j,(H i j)^2)/R i := by
        rw [Finset.sum_div]
        apply sum_congr rfl
        intro j _
        simp [u,pow_two,mul_div_assoc]
      _ = R i := by
        rw [← hRsq i]
        by_cases h : R i=0
        · simp [h]
        · rw [pow_two,mul_div_assoc,div_self h,mul_one]
  have h := finite_vector_bound_from_krivine H I u v hu hv
  simp_rw [hdot,hrow] at h
  exact (le_abs_self _).trans h

/-- A signed-box bound 4B implies the needed dimension-free row budget
with the exact already-imported Krivine constant below two. -/
theorem matrix_row_budget_of_signed_bound (H : Matrix I I ℝ) (B : ℝ) (hB : 0≤B)
    (h : ∀ s t : I → ℝ, (∀ i,s i=1 ∨ s i = -1) →
      (∀ i,t i=1 ∨ t i = -1) → |qbilin H s t| ≤ 4*B) :
    (∑ i,rowSquareNorm H i) ≤ 8*B := by
  have hn := (PaperLib.Matrix.signBilinearNorm_le_iff (N:=H) (by positivity : 0≤4*B)).2 h
  calc
    _ ≤ PaperLib.Matrix.krivineConst*PaperLib.Matrix.signBilinearNorm H :=
      matrix_row_l2_sum_le H
    _ ≤ PaperLib.Matrix.krivineConst*(4*B) :=
      mul_le_mul_of_nonneg_left hn PaperLib.Matrix.krivineConst_pos.le
    _ ≤ 2*(4*B) := mul_le_mul_of_nonneg_right PaperLib.Matrix.krivineConst_lt_two.le (by positivity)
    _ = _ := by ring

end
end Nightfall.GEv6.HeatBath
