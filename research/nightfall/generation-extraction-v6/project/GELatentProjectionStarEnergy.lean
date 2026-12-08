import GELatentProjectionProjectedInfluence

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype T] [DecidableEq T]

/-- If the projected target accounts for half the posterior variance, a
single original coordinate has energy of order v^(5/2) / d^6. This takes
the influence theorem on the seed law without using the label as a query. -/
theorem star_projected_energy_alternative
    (P : T → I → A → ℝ) (q : I → A → ℝ) (κ : I → Seed A T → ℝ)
    (hκ : SeedCoupling P q κ) (hP0 : ∀ θ i a, 0 ≤ P θ i a)
    (π : T → ℝ) (hp : ∀ θ, 0 ≤ π θ) (hp1 : ∑ θ,π θ=1)
    (g : (I → A) → ℝ) (d : ℕ) (hd : 0 < d)
    (hg : HasProdDegreeLE g d) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (v : ℝ) (hv : 0 < v)
    (hvar : v/2 ≤ pvar κ (latentProjection π (dec (ι := I)) g)) :
    ∃ j : I, Real.sqrt (3*(v/2)^5 / (12500*(Real.pi^2*(d:ℝ)^2)^6)) ≤
      ∑ θ,π θ * pinfl (P θ) g j := by
  classical
  let F := latentProjection π (dec (ι := I)) g
  have hdeg : HasProdDegreeLE F d := latent_projection_preserves_degree π _ g d hg
  have hunit (u : I → Seed A T) : |F u| ≤ 1 := by
    unfold F latentProjection
    rw [abs_of_nonneg (Finset.sum_nonneg (fun θ _ => mul_nonneg (hp θ) (hb _).1))]
    calc
      _ ≤ ∑ θ,π θ * 1 := Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hb _).2 (hp θ)
      _ = 1 := by simp [hp1]
  have hvar0 : 0 < pvar κ F := (by linarith : 0 < v/2).trans_le hvar
  obtain ⟨j,hj⟩ := product_influence κ hκ.nonneg hκ.total d F hunit (by exact_mod_cast hdeg) hvar0
  let C : ℝ := 12500*(Real.pi^2*(d:ℝ)^2)^6
  have hC : 0 < C := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    dsimp [C]
    positivity
  have hpow : (v/2)^5 ≤ (pvar κ F)^5 := pow_le_pow_left₀ (by linarith) hvar 5
  have hpinfl : 0 ≤ pinfl κ F j := by
    unfold pinfl
    exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (seedMass_nonneg κ hκ.nonneg u) (hκ.nonneg j b)) (by positivity)
  have hj' : 3*(pvar κ F)^5 ≤ C*(pinfl κ F j)^2 := by
    push_cast at hj
    simpa [C] using hj
  refine ⟨j,?_⟩
  calc
    Real.sqrt (3*(v/2)^5/C) ≤ Real.sqrt ((pinfl κ F j)^2) := by
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ hC]
      linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 3)]
    _ = pinfl κ F j := Real.sqrt_sq hpinfl
    _ ≤ _ := star_seed_projected_influence P q κ hκ π hp hp1 g j

end
end Nightfall.GEv6.LatentProjection
