import GELatentProjectionCoupledRetention

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Nonempty B]

/-- The retained expectation is exactly zero when the retained rows
identify the two realizations. Thus the small switch bound controls the
true squared difference, not the difference of two unspecified costs. -/
theorem independent_switch_square_bound
    (left right : I → B → A) (g : (I → A) → ℝ) (d : ℕ)
    (hg : HasProdDegreeLE g d) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (q : I → B → ℝ) (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hq0 : ∀ i b, 0 ≤ q i b) (hq1 : ∀ i, ∑ b, q i b = 1)
    (hD : ∀ i, 1-η ≤ ∑ b ∈ univ.filter (fun b => left i b = right i b), q i b) :
    productExpectation q (fun z =>
      (g (fun i => left i (z i)) - g (fun i => right i (z i)))^2) ≤ 8*(d:ℝ)^2*η := by
  classical
  let D : I → Finset B := fun i => univ.filter (fun b => left i b = right i b)
  let r : I → B → ℝ := fun i => retainedRow (q i) (D i)
  let s : (I → B) → ℝ := fun z =>
    (g (fun i => left i (z i)) - g (fun i => right i (z i)))^2
  have hzero : productExpectation r s = 0 := by
    unfold productExpectation
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : ∀ i, left i (z i) = right i (z i)
    · have he : (fun i => left i (z i)) = (fun i => right i (z i)) := funext hz
      simp [s, he]
    · push_neg at hz
      obtain ⟨i, hi⟩ := hz
      have hz' : r i (z i) = 0 := by simp [r,retainedRow,D,hi]
      have hp : (∏ j, r j (z j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hz'
      simp [hp]
  have h := coupled_square_retention_bound left right g d hg hb q D η hη hη1 hq0 hq1 hD
  change |productExpectation q s - productExpectation r s| ≤ _ at h
  rw [hzero, sub_zero] at h
  exact (le_abs_self _).trans h

end
end Nightfall.GEv6.LatentProjection
