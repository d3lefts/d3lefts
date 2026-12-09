import GEQuadraticBilinearBridge

namespace Nightfall.GEv6.QuadraticTransfer
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Multiaffine interpolation on a single coordinate for any zero-diagonal
matrix. No symmetry or probability measure is needed. -/
theorem zero_diagonal_update_interpolation
    (M : Matrix I I ℝ) (hM : ∀ i,M i i=0)
    (x : I → ℝ) (i : I) :
    qbilin M x x =
      ((1+x i)/2)*qbilin M (Function.update x i 1) (Function.update x i 1) +
      ((1-x i)/2)*qbilin M (Function.update x i (-1)) (Function.update x i (-1)) := by
  unfold qbilin
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hj : j=i <;> by_cases hk : k=i
  · subst j
    subst k
    simp [hM]
  · subst j
    simp only [Function.update_self,Function.update_of_ne hk]
    ring
  · subst k
    simp only [Function.update_self,Function.update_of_ne hj]
    ring
  · simp only [Function.update_of_ne hj,Function.update_of_ne hk]
    ring

/-- A constant plus a zero-diagonal quadratic has the same uniform bound
on the box as on sign inputs. The proof replaces at most one coordinate
at each induction step; repeated or deterministic coordinates cause no loss. -/
theorem zero_diagonal_cube_bound_extends
    (M : Matrix I I ℝ) (hM : ∀ i,M i i=0) (b B : ℝ)
    (hs : ∀ x : I → ℝ, (∀ i,x i=1 ∨ x i = -1) →
      |b+qbilin M x x| ≤ B) :
    ∀ x : I → ℝ, (∀ i,|x i| ≤ 1) → |b+qbilin M x x| ≤ B := by
  classical
  have aux (S : Finset I) :
      ∀ x : I → ℝ, (∀ i,|x i|≤1) →
        (∀ i ∉ S,x i=1 ∨ x i = -1) → |b+qbilin M x x| ≤ B := by
    induction S using Finset.induction_on with
    | empty =>
      intro x _ h
      exact hs x (fun i => h i (notMem_empty i))
    | insert i S hi ih =>
      intro x hx h
      let X := Function.update x i (1:ℝ)
      let Y := Function.update x i (-1:ℝ)
      have hX1 (j : I) : |X j| ≤ 1 := by
        by_cases hj : j=i
        · subst j; simp [X]
        · simpa [X,Function.update_of_ne hj] using hx j
      have hY1 (j : I) : |Y j| ≤ 1 := by
        by_cases hj : j=i
        · subst j; simp [Y]
        · simpa [Y,Function.update_of_ne hj] using hx j
      have hX := ih X hX1 (fun j hj => by
        by_cases hj' : j=i
        · subst j; simp [X]
        · simpa [X,Function.update_of_ne hj'] using h j (by simp [hj,hj']))
      have hY := ih Y hY1 (fun j hj => by
        by_cases hj' : j=i
        · subst j; simp [Y]
        · simpa [Y,Function.update_of_ne hj'] using h j (by simp [hj,hj']))
      have hx' := abs_le.mp (hx i)
      have hL : 0 ≤ (1+x i)/2 := by linarith
      have hR : 0 ≤ (1-x i)/2 := by linarith
      have he :
          b+qbilin M x x =
            ((1+x i)/2)*(b+qbilin M X X)+((1-x i)/2)*(b+qbilin M Y Y) := by
        rw [zero_diagonal_update_interpolation M hM x i]
        change b+_ = ((1+x i)/2)*(b+qbilin M X X)+((1-x i)/2)*(b+qbilin M Y Y)
        unfold X Y
        ring
      rw [he]
      calc
        _ ≤ |((1+x i)/2)*(b+qbilin M X X)|+|((1-x i)/2)*(b+qbilin M Y Y)| := abs_add_le _ _
        _ ≤ ((1+x i)/2)*B+((1-x i)/2)*B := by
          rw [abs_mul,abs_mul,abs_of_nonneg hL,abs_of_nonneg hR]
          exact add_le_add (mul_le_mul_of_nonneg_left hX hL) (mul_le_mul_of_nonneg_left hY hR)
        _ = B := by ring
  intro x hx
  exact aux univ x hx (fun i h => False.elim (h (mem_univ i)))

end
end Nightfall.GEv6.QuadraticTransfer
