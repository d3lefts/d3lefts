import GELatentProjectionSwitchPath

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Apply the interpolation bound to the manuscript's actual product degree
predicate, independently of the choice of its sparse representation. -/
theorem bounded_degree_expectation_small_switch
    (g : (I → A) → ℝ) (d : ℕ) (hg : HasProdDegreeLE g d)
    (p q : I → A → ℝ) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hp : ∀ t ∈ Set.Icc (0:ℝ) (1/η), ∀ i a, 0 ≤ affineRows p q t i a)
    (hs : ∀ t ∈ Set.Icc (0:ℝ) (1/η), ∀ i, ∑ a, affineRows p q t i a = 1)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |productExpectation q g - productExpectation p g| ≤ 2*(d:ℝ)^2*η := by
  classical
  obtain ⟨c, hc0, hc⟩ := hg
  let support (k : Finset I × (I → A)) : Finset I :=
    if k.1.card ≤ d then k.1 else ∅
  have hsupport (k : Finset I × (I → A)) : (support k).card ≤ d := by
    by_cases hk : k.1.card ≤ d
    · simpa [support,hk] using hk
    · simp [support,hk]
  have heq (x : I → A) : g x =
      ∑ k : Finset I × (I → A), c k.1 k.2 * indMono (support k) k.2 x := by
    rw [hc, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro a _
    by_cases hS : S.card ≤ d
    · simp [support,hS]
    · simp [support,hS,hc0 S (by omega) a]
  apply sparse_expectation_small_switch univ support Prod.snd (fun k => c k.1 k.2)
    g heq d (fun k _ => hsupport k) p q η hη hη1 hp hs hb

end
end Nightfall.GEv6.LatentProjection
