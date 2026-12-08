import GELatentProjectionSwitchPath
import Route1LatentDegree

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1LatentDegree
open Nightfall.ProductSpace.RowBound (HasProdDegreeLE)
noncomputable section
variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Nonempty B]

/-- The squared difference of two coordinatewise realizations of a
degree-d observable has degree at most 2d in the joint switches. -/
theorem switched_difference_square_degree
    (left right : I → B → A) (g : (I → A) → ℝ) (d : ℕ)
    (hg : HasProdDegreeLE g d) :
    HasProdDegreeLE (fun z => (g (fun i => left i (z i)) -
      g (fun i => right i (z i)))^2) (2*d) := by
  classical
  obtain ⟨a, ha0, ha⟩ := hg
  let term (S : Finset I) (t : I → A) (z : I → B) :=
    a S t * (Nightfall.ProductSpace.RowBound.indMono S t (fun i => left i (z i)) -
      Nightfall.ProductSpace.RowBound.indMono S t (fun i => right i (z i)))
  have hdiff (z : I → B) : g (fun i => left i (z i)) - g (fun i => right i (z i)) =
      ∑ S : Finset I, ∑ t : I → A, term S t z := by
    rw [ha, ha]
    simp only [term, mul_sub, Finset.sum_sub_distrib]
  have hterm (S R : Finset I) (t u : I → A) :
      DegreeLE (fun z => term S t z * term R u z) (2*d) := by
    have hsupp (K : Finset I) (a' : I → A) : SupportedOn K (term K a') := by
      intro x y hxy
      have hm (side : I → B → A) :
          Nightfall.ProductSpace.RowBound.indMono K a' (fun i => side i (x i)) =
          Nightfall.ProductSpace.RowBound.indMono K a' (fun i => side i (y i)) := by
        unfold Nightfall.ProductSpace.RowBound.indMono
        exact Finset.prod_congr rfl fun i hi => congrArg
          (fun b => if side i b = a' i then (1:ℝ) else 0) (hxy i hi)
      unfold term
      rw [hm left, hm right]
    by_cases hS : S.card ≤ d
    · by_cases hR : R.card ≤ d
      · apply degree_of_supported (S ∪ R)
        · intro x y hxy
          change term S t x * term R u x = term S t y * term R u y
          rw [hsupp S t x y (fun i hi => hxy i (Finset.mem_union_left _ hi)),
            hsupp R u x y (fun i hi => hxy i (Finset.mem_union_right _ hi))]
        · exact (Finset.card_union_le S R).trans (by omega)
      · simpa [term,ha0 R (by omega) u] using (degree_zero (ι := I) (α := B) (2*d))
    · simpa [term,ha0 S (by omega) t] using (degree_zero (ι := I) (α := B) (2*d))
  have heq : (fun z => (g (fun i => left i (z i)) - g (fun i => right i (z i)))^2) =
      fun z => ∑ S : Finset I, ∑ t : I → A, ∑ R : Finset I, ∑ u : I → A,
        term S t z * term R u z := by
    funext z
    rw [hdiff, pow_two]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [heq]
  change DegreeLE _ _
  exact degree_sum _ _ (fun S => degree_sum _ _ (fun t =>
    degree_sum _ _ (fun R => degree_sum _ _ (hterm S R t))))

end
end Nightfall.GEv6.LatentProjection
