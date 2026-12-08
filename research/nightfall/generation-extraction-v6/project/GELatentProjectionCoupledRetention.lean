import GELatentProjectionSwitchDegree
import GELatentProjectionSwitchModel
import GELatentProjectionSwitchRows

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Nonempty B]

/-- The genuine coupled squared-difference expectation changes by at most
8 d²η on restricting each row to retained states of mass at least 1−η. -/
theorem coupled_square_retention_bound
    (left right : I → B → A) (g : (I → A) → ℝ) (d : ℕ)
    (hg : HasProdDegreeLE g d) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (q : I → B → ℝ) (D : I → Finset B) (η : ℝ)
    (hη : 0 < η) (hη1 : η < 1)
    (hq0 : ∀ i b, 0 ≤ q i b) (hq1 : ∀ i, ∑ b, q i b = 1)
    (hD : ∀ i, 1-η ≤ ∑ b ∈ D i, q i b) :
    let s : (I → B) → ℝ := fun z =>
      (g (fun i => left i (z i)) - g (fun i => right i (z i)))^2
    let r : I → B → ℝ := fun i => retainedRow (q i) (D i)
    |productExpectation q s - productExpectation r s| ≤ 8*(d:ℝ)^2*η := by
  dsimp only
  let r : I → B → ℝ := fun i => retainedRow (q i) (D i)
  let s : (I → B) → ℝ := fun z =>
    (g (fun i => left i (z i)) - g (fun i => right i (z i)))^2
  have hret (i : I) := retainedRow_law (q i) (D i) η (hq0 i) hη1 (hD i)
  have ha (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (1/η)) (i : I) :=
    dominatedRow_affine_law (r i) (q i) η t hη ht.1 ht.2
      (fun b => ((hret i).2 b).1) (fun b => ((hret i).2 b).2) (hret i).1 (hq1 i)
  have hs : ∀ z, 0 ≤ s z ∧ s z ≤ 1 := by
    intro z
    let a := g (fun i => left i (z i))
    let b := g (fun i => right i (z i))
    change 0 ≤ (a-b)^2 ∧ (a-b)^2 ≤ 1
    have ha' : 0 ≤ a ∧ a ≤ 1 := hb _
    have hb' : 0 ≤ b ∧ b ≤ 1 := hb _
    refine ⟨sq_nonneg _, ?_⟩
    have hlow : 0 ≤ 1-(a-b) := by linarith [ha'.2,hb'.1]
    have hhigh : 0 ≤ 1+(a-b) := by linarith [ha'.1,hb'.2]
    nlinarith [mul_nonneg hlow hhigh]
  have h := bounded_degree_expectation_small_switch s (2*d)
    (switched_difference_square_degree left right g d hg) r q η hη hη1.le
    (fun t ht i b => (ha t ht i).1 b) (fun t ht i => (ha t ht i).2) hs
  change |productExpectation q s - productExpectation r s| ≤ 8*(d:ℝ)^2*η
  push_cast at h
  convert h using 1 <;> ring

end
end Nightfall.GEv6.LatentProjection
