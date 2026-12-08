import GELatentProjectionStarEnergy
import GELatentProjectionStarScatter
import GELatentProjectionActualCubicRead

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype T] [DecidableEq T] [Nonempty T]

/-- The drift dichotomy on the original product mixture. Seed and label
are used only to prove existence of an original coordinate. -/
theorem actual_posterior_energy_or_information
    (P : T → I → A → ℝ) (hP0 : ∀ θ i a, 0 ≤ P θ i a)
    (hP1 : ∀ θ i, ∑ a, P θ i a=1)
    (π : T → ℝ) (hp : ∀ θ, 0 ≤ π θ) (hp1 : ∑ θ,π θ=1)
    (g : (I → A) → ℝ) (d : ℕ) (hd : 0 < d)
    (hg : HasProdDegreeLE g d) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (v : ℝ) (hv : 0 < v) (hv1 : v ≤ 1)
    (hvdef : v = ∑ θ,π θ*pexp (P θ)
      (fun x => (g x - ∑ η,π η*pexp (P η) g)^2)) :
    ∃ j : I,
      Real.sqrt (3*(v/2)^5/(12500*(Real.pi^2*(d:ℝ)^2)^6)) ≤
        (∑ θ,π θ*pinfl (P θ) g j) ∨
      v^3/(93312*(Real.pi^2*(d:ℝ)^2)*((d:ℝ)^2)^2) <
        ∑ θ,π θ*kl (P θ j) (qmix P π j) := by
  classical
  have hπpos : 0 < Vs π := by unfold Vs; rw [hp1]; norm_num
  let q := qmix P π
  obtain ⟨κ,hκ⟩ := seed_coupling_exists P hP0 hP1 q
    (qmix_nonneg P hP0 π hp) (fun j => qmix_sum P hP1 π hπpos j)
  let F := latentProjection π (dec (ι := I)) g
  let G := fun (θ : T) (u : I → Seed A T) => g (compOf θ u)
  let m := pexp κ F
  have hswap (a : T → (I → Seed A T) → ℝ) :
      (∑ u,seedMass κ u*(∑ θ,π θ*a θ u)) =
        ∑ θ,π θ*(∑ u,seedMass κ u*a θ u) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro θ _
    exact Finset.sum_congr rfl fun u _ => by ring
  have hm : m = ∑ θ,π θ*pexp (P θ) g := by
    change (∑ u,seedMass κ u*(∑ θ,π θ*G θ u)) = _
    rw [hswap]
    exact Finset.sum_congr rfl fun θ _ => congrArg (fun r => π θ*r)
      (seed_comp_pexp P q κ hκ θ g)
  have hRisk : (∑ u,seedMass κ u*(∑ θ,π θ*(G θ u-m)^2)) = v := by
    rw [hswap, hvdef, hm]
    exact Finset.sum_congr rfl fun θ _ => congrArg (fun r => π θ*r)
      (seed_comp_pexp P q κ hκ θ (fun x => (g x-∑ η,π η*pexp (P η) g)^2))
  have hs := joint_risk_seed_or_label (seedMass κ) π G hp1
  change (∑ u,seedMass κ u*(∑ θ,π θ*(G θ u-m)^2))/2 ≤ pvar κ F ∨
    (∑ u,seedMass κ u*(∑ θ,π θ*(G θ u-m)^2))/2 ≤
      (∑ u,seedMass κ u*(∑ θ,π θ*(G θ u-F u)^2)) at hs
  rw [hRisk] at hs
  rcases hs with hs | hs
  · obtain ⟨j,hj⟩ := star_projected_energy_alternative P q κ hκ hP0
      π hp hp1 g d hd hg hb v hv hs
    exact ⟨j,Or.inl hj⟩
  · obtain ⟨j,hj⟩ := star_label_scatter_forces_rare_coordinate P q κ hκ
      π hp hp1 g d hd hg hb v hv hv1 hs
    have hD : 0 < (d:ℝ)^2 := by exact_mod_cast (show 0 < d^2 by positivity)
    refine ⟨j,Or.inr ?_⟩
    exact actual_cubic_read_drift P hP0 hP1 π hp hp1 j v _ _ hv
      (mul_pos (pow_pos Real.pi_pos 2) hD) hD hj

end
end Nightfall.GEv6.LatentProjection
