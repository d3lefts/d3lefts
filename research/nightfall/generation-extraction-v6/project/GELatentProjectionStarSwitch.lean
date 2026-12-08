import GELatentProjectionIndependentSwitch
import Route1Lift

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype T] [DecidableEq T]

/-- Apply the sharpened small-switch estimate to one label of the actual
maximal-star seed law, after fixing the rare coordinates at that label. -/
theorem star_seed_small_switch
    (P : T → I → A → ℝ) (q : I → A → ℝ) (κ : I → Seed A T → ℝ)
    (hκ : SeedCoupling P q κ) (g : (I → A) → ℝ) (d : ℕ)
    (hg : HasProdDegreeLE g d) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (L : Finset I) (θ : T) (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hsmall : ∀ i, i ∉ L → tvd (P θ i) (q i) ≤ η) :
    (∑ u, seedMass κ u *
        (g (fun i => if i ∈ L then compOf θ u i else refOf u i) -
          g (compOf θ u))^2) ≤ 8*(d:ℝ)^2*η := by
  classical
  let left : I → Seed A T → A := fun i v => if i ∈ L then v.2 θ else v.1
  let right : I → Seed A T → A := fun _ v => v.2 θ
  have hdiag (i : I) :
      1-η ≤ ∑ v ∈ univ.filter (fun v => left i v = right i v), κ i v := by
    by_cases hi : i ∈ L
    · simp only [left,right,if_pos hi,eq_self,Finset.filter_true_of_mem, hκ.total]
      linarith [hη]
    · have hm := (hκ.mis i θ).trans (hsmall i hi)
      have hsplit : (∑ v ∈ univ.filter (fun v : Seed A T => v.2 θ ≠ v.1), κ i v) +
          (∑ v ∈ univ.filter (fun v : Seed A T => v.1 = v.2 θ), κ i v) = 1 := by
        rw [← hκ.total i]
        simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : v.2 θ = v.1
        · simp [h]
        · simp [h,Ne.symm h]
      simp only [left,right,if_neg hi]
      linarith
  have h := independent_switch_square_bound left right g d hg hb κ η hη hη1
    hκ.nonneg hκ.total hdiag
  simpa only [left,right,compOf,refOf,productExpectation,seedMass,mul_comm] using h

end
end Nightfall.GEv6.LatentProjection
