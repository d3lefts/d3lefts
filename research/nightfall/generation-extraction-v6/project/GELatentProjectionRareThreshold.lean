import GELatentProjectionRiskSplit

namespace Nightfall.GEv6.LatentProjection
open Finset
noncomputable section
variable {T Z I : Type} [Fintype T] [Fintype Z] [Fintype I]

/-- The conditional mean minimizes squared error, and two switch losses
control its label scatter. Direct squared triangle avoids a change of norm. -/
theorem label_scatter_le_switch_losses (π : T → ℝ) (μ : Z → ℝ)
    (g y : T → Z → ℝ) (r : Z → ℝ)
    (hp : ∀ θ, 0 ≤ π θ) (hm : ∀ z, 0 ≤ μ z) (hp1 : ∑ θ, π θ = 1) :
    let f := fun z => ∑ θ, π θ*g θ z
    (∑ z, μ z*(∑ θ,π θ*(g θ z-f z)^2)) ≤
      2*((∑ z,μ z*(∑ θ,π θ*(r z-y θ z)^2)) +
        ∑ z,μ z*(∑ θ,π θ*(y θ z-g θ z)^2)) := by
  dsimp only
  let f := fun z => ∑ θ, π θ*g θ z
  change (∑ z, μ z*(∑ θ,π θ*(g θ z-f z)^2)) ≤ _
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  rw [← mul_add]
  rw [mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hm z)
  have he : (∑ θ,π θ*(g θ z-r z)^2) =
      (∑ θ,π θ*(g θ z-f z)^2)+(f z-r z)^2 := by
    have hc : ∑ θ,π θ*(g θ z-f z) = 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp1,one_mul]
      exact sub_self (f z)
    calc
      _ = ∑ θ, (π θ*(g θ z-f z)^2+
          (2*(f z-r z))*(π θ*(g θ z-f z))+(f z-r z)^2*π θ) :=
        Finset.sum_congr rfl fun θ _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
          ← Finset.mul_sum,← Finset.mul_sum,hc,hp1]
        ring
  calc
    _ ≤ ∑ θ,π θ*(g θ z-r z)^2 := by rw [he]; linarith [sq_nonneg (f z-r z)]
    _ ≤ ∑ θ,π θ*(2*((r z-y θ z)^2 + (y θ z-g θ z)^2)) := by
      apply Finset.sum_le_sum
      intro θ _
      apply mul_le_mul_of_nonneg_left _ (hp θ)
      nlinarith [sq_nonneg (r z - 2*y θ z + g θ z)]
    _ = _ := by
      simp only [← mul_assoc, mul_comm (π _) 2, mul_assoc, ← Finset.mul_sum,
        mul_add, Finset.sum_add_distrib]

/-- The pinned Markov constant 8d² still forces a rare coordinate. This
chooses a smaller switch threshold than the sharper written 4d² bound. -/
theorem rare_coordinate_of_label_scatter
    (r : I → ℝ) (v K D L near far : ℝ)
    (hv : 0 < v) (hK : 0 < K) (hD : 0 < D)
    (hL : v/2 ≤ L) (hsplit : L ≤ 2*(near+far))
    (hfar : far ≤ 8*D*(v/(72*D)))
    (hnear : (∀ i, r i ≤ v/(18*K)) → near ≤ K*(v/(18*K))) :
    ∃ i, v/(18*K) < r i := by
  by_contra! habs
  have hnear' := hnear habs
  have e1 : K*(v/(18*K)) = v/18 := by field_simp
  have e2 : 8*D*(v/(72*D)) = v/9 := by field_simp <;> ring
  rw [e1] at hnear'
  rw [e2] at hfar
  linarith

end
end Nightfall.GEv6.LatentProjection
