import GELatentProjectionSeedAverage
import Route1Lift

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Transfer Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype T] [DecidableEq T]

/-- Jensen's contraction on the actual one-coordinate resampling pairs.
This binds the product energy of the projected target to the corresponding
original input coordinate, with no access to the mixing label. -/
theorem star_seed_projected_influence
    (P : T → I → A → ℝ) (q : I → A → ℝ) (κ : I → Seed A T → ℝ)
    (hκ : SeedCoupling P q κ) (π : T → ℝ)
    (hp : ∀ θ, 0 ≤ π θ) (hp1 : ∑ θ,π θ=1) (g : (I → A) → ℝ) (j : I) :
    pinfl κ (latentProjection π (dec (ι := I)) g) j ≤
      ∑ θ,π θ * pinfl (P θ) g j := by
  classical
  let F := latentProjection π (dec (ι := I)) g
  change pinfl κ F j ≤ _
  have hc (u : I → Seed A T) (v : Seed A T) :=
    latent_projection_seed_pair_contraction π (dec (ι := I)) g hp hp1
      u (Function.update u j v)
  have hupdate (θ : T) (u : I → Seed A T) (v : Seed A T) :
      compOf θ (Function.update u j v) = Function.update (compOf θ u) j (v.2 θ) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [compOf]
    · simp [compOf, Function.update_of_ne hi]
  let D (θ : T) (x : I → A) (b : A) := (g x - g (Function.update x j b))^2 / 2
  have hpt (u : I → Seed A T) (v : Seed A T) :
      (F u - F (Function.update u j v))^2/2 ≤
        ∑ θ,π θ*D θ (compOf θ u) (v.2 θ) := by
    have h := hc u v
    change (F u - F (Function.update u j v))^2 ≤
      ∑ θ,π θ*(g (compOf θ u)-g (compOf θ (Function.update u j v)))^2 at h
    simp only [hupdate] at h
    calc
      _ ≤ (∑ θ,π θ*(g (compOf θ u)-g (Function.update (compOf θ u) j (v.2 θ)))^2)/2 :=
        div_le_div_of_nonneg_right h (by norm_num)
      _ = _ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun θ _ => by dsimp only [D]; ring
  have hpush (θ : T) (u : I → Seed A T) :
      (∑ v,κ j v * D θ (compOf θ u) (v.2 θ)) =
          ∑ b,P θ j b * D θ (compOf θ u) b := by
    rw [← Finset.sum_fiberwise univ (fun v : Seed A T => v.2 θ)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hκ.comp j θ b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v hv => by
      have he := (Finset.mem_filter.mp hv).2
      rw [he]
  calc
    _ ≤ ∑ u,∑ v,prodMass κ u * κ j v *
             (∑ θ, π θ * D θ (compOf θ u) (v.2 θ)) := by
      unfold pinfl
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (hpt u v)
          (mul_nonneg (seedMass_nonneg κ hκ.nonneg u) (hκ.nonneg j v))
    _ = ∑ θ,π θ*(∑ u,seedMass κ u*(∑ v,κ j v*D θ (compOf θ u) (v.2 θ))) := by
      simp_rw [Finset.mul_sum]
      let z (u : I → Seed A T) (v : Seed A T) (θ : T) :=
        prodMass κ u * κ j v * (π θ * D θ (compOf θ u) (v.2 θ))
      calc
        (∑ u,∑ v,∑ θ,z u v θ) = ∑ u,∑ θ,∑ v,z u v θ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ θ,∑ u,∑ v,z u v θ := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro θ _
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          change prodMass κ u * κ j v * (π θ * D θ (compOf θ u) (v.2 θ)) =
            π θ * (prodMass κ u * (κ j v * D θ (compOf θ u) (v.2 θ)))
          ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro θ _
      rw [show (∑ u,seedMass κ u*(∑ v,κ j v*D θ (compOf θ u) (v.2 θ))) =
          ∑ u,seedMass κ u*(∑ b,P θ j b*D θ (compOf θ u) b) from
          Finset.sum_congr rfl (fun u _ => congrArg (fun z => seedMass κ u*z) (hpush θ u))]
      rw [seed_comp_pexp P q κ hκ θ (fun x => ∑ b,P θ j b*D θ x b)]
      unfold pexp pinfl
      apply congrArg (fun a => π θ * a)
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by dsimp only [D]; ring

end
end Nightfall.GEv6.LatentProjection
