import GELatentProjectionSeedAverage

namespace Nightfall.GEv6.LatentProjection
open Finset
noncomputable section
variable {Z T : Type} [Fintype Z] [Fintype T]

/-- For an independent label and seed, the actual joint squared loss about
the joint mean splits into seed-projection variance and conditional label
scatter. No optimality or independence among the seed coordinates is used. -/
theorem joint_risk_seed_label_decomposition (μ : Z → ℝ) (π : T → ℝ)
    (g : T → Z → ℝ) (hπ1 : ∑ θ, π θ = 1) :
    let f := fun z => ∑ θ, π θ*g θ z
    let m := ∑ z, μ z*f z
    (∑ z, μ z*(∑ θ, π θ*(g θ z-m)^2)) =
      (∑ z, μ z*(f z-m)^2) + ∑ z, μ z*(∑ θ, π θ*(g θ z-f z)^2) := by
  dsimp only
  let f := fun z => ∑ θ, π θ*g θ z
  let m := ∑ z, μ z*f z
  change (∑ z, μ z*(∑ θ, π θ*(g θ z-m)^2)) =
    (∑ z, μ z*(f z-m)^2) + ∑ z, μ z*(∑ θ, π θ*(g θ z-f z)^2)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [← mul_add]
  congr 1
  have hcenter : ∑ θ, π θ*(g θ z-f z) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
    change f z - f z = 0
    exact sub_self _
  calc
    _ = ∑ θ, (π θ*(g θ z-f z)^2 +
        (2*(f z-m))*(π θ*(g θ z-f z)) + (f z-m)^2*π θ) :=
      Finset.sum_congr rfl fun θ _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hcenter, hπ1]
      ring

/-- The bias/label alternative used at each reached posterior creates no
additional readings and exhausts all positive-risk states. -/
theorem joint_risk_seed_or_label (μ : Z → ℝ) (π : T → ℝ)
    (g : T → Z → ℝ) (hπ1 : ∑ θ, π θ = 1) :
    let f := fun z => ∑ θ, π θ*g θ z
    let m := ∑ z, μ z*f z
    let v := ∑ z, μ z*(∑ θ, π θ*(g θ z-m)^2)
    v/2 ≤ (∑ z, μ z*(f z-m)^2) ∨
    v/2 ≤ ∑ z, μ z*(∑ θ, π θ*(g θ z-f z)^2) := by
  dsimp only
  have h := joint_risk_seed_label_decomposition μ π g hπ1
  dsimp only at h
  by_contra! hh
  linarith [hh.1, hh.2]

end
end Nightfall.GEv6.LatentProjection
