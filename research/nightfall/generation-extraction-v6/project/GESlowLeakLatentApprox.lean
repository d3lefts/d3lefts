import GEReachableReadLeak

namespace Nightfall.GEv6
open Finset
noncomputable section

/-- The squared-distance bridge in the printed slow-leak argument. The
weights are those of the same joint law in both approximations. -/
theorem weighted_two_stage_mse {J : Type} [Fintype J]
    (p u f g : J → ℝ) (η τ : ℝ) (hp : ∀ j, 0 ≤ p j)
    (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hu : ∑ j, p j * (u j-f j)^2 ≤ η)
    (hg : ∑ j, p j * (f j-g j)^2 ≤ τ) :
    ∑ j, p j * (u j-g j)^2 ≤ (Real.sqrt τ + Real.sqrt η)^2 := by
  let A := fun j => p j * (u j-f j)^2
  let B := fun j => p j * (f j-g j)^2
  let C := fun j => p j * (u j-f j)*(f j-g j)
  have hA (j : J) : 0 ≤ A j := mul_nonneg (hp j) (sq_nonneg _)
  have hB (j : J) : 0 ≤ B j := mul_nonneg (hp j) (sq_nonneg _)
  have hC (j : J) : C j^2 ≤ A j * B j := by
    dsimp [A,B,C]
    exact le_of_eq (by ring)
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := (univ : Finset J))
    (fun j _ => hA j) (fun j _ => hB j) (fun j _ => hC j)
  have hprod : (∑ j, A j)*(∑ j, B j) ≤ η*τ :=
    mul_le_mul hu hg (Finset.sum_nonneg (fun j _ => hB j)) hη
  have hc2 : (∑ j, C j)^2 ≤ (Real.sqrt τ*Real.sqrt η)^2 := by
    rw [mul_pow,Real.sq_sqrt hτ,Real.sq_sqrt hη,mul_comm τ]
    exact hc.trans hprod
  have hcs : ∑ j, C j ≤ Real.sqrt τ*Real.sqrt η := by
    by_contra! h
    have hz : 0 ≤ Real.sqrt τ*Real.sqrt η := by positivity
    exact (not_lt_of_ge hc2) (pow_lt_pow_left₀ h hz two_ne_zero)
  have hexp : (∑ j,p j*(u j-g j)^2) =
      (∑ j,A j) + (∑ j,B j) + 2*(∑ j,C j) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [A,B,C]
    ring
  rw [hexp,add_sq,Real.sq_sqrt hτ,Real.sq_sqrt hη]
  nlinarith

theorem actual_slow_leak_latent_approximation {X T I A : Type}
    [Fintype X] [Fintype T] [Fintype A] [DecidableEq I] [DecidableEq A]
    (obs : I → X → A) (r : ReadTree I A) (n : ℕ)
    (w : T → ℝ) (Q : T → X → ℝ)
    (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hQ0 : ∀ t x, 0 ≤ Q t x) (hQ1 : ∀ t, ∑ x, Q t x = 1) (hfit : Fits n r)
    (u : T → ℝ) (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1)
    (f : X → ℝ) (est : ↥(possibleReadTranscripts r) → ℝ) (ρ γ η τ : ℝ)
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hcap : reachableReadLeak obs ρ w Q r)
    (hf : (∑ t, ∑ x, w t * Q t x * (u t-f x)^2) ≤ η)
    (herr : (∑ t, ∑ x, w t * Q t x * (f x-est (treeTranscript obs r x))^2) ≤ τ)
    (hgap : (Real.sqrt τ + Real.sqrt η)^2 ≤
      (∑ t, w t * u t^2 - (∑ t, w t * u t)^2) - γ) :
    0 < ρ ∧ 2 * γ / ρ ≤ (n : ℝ) := by
  apply actual_reachable_slow_leak_lower obs r n w Q hw0 hw1 hQ0 hQ1 hfit
    u hu0 hu1 est ρ γ hρ hγ hcap
  apply le_trans _ hgap
  rw [← Fintype.sum_prod_type (fun z : T × X =>
    w z.1 * Q z.1 z.2 * (u z.1 - est (treeTranscript obs r z.2))^2)]
  apply weighted_two_stage_mse
    (fun z : T × X => w z.1 * Q z.1 z.2) (fun z => u z.1) (fun z => f z.2)
    (fun z => est (treeTranscript obs r z.2)) η τ
  · intro z
    exact mul_nonneg (hw0 z.1) (hQ0 z.1 z.2)
  · exact hη
  · exact hτ
  · rw [Fintype.sum_prod_type]
    exact hf
  · rw [Fintype.sum_prod_type]
    exact herr

end
end Nightfall.GEv6
