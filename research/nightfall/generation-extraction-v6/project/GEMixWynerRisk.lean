import GEMixWynerComposition
import GEMixReductionExact

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.Route1Polylog
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.RowBound
open Classical
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem compressed_sign_effect_unit (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a)
    (hw : ∑ a, pw a = 1) (M : ι → ι → ℂ) (hM : IsEffect M) (z : ι → Bool) :
    0 ≤ accept (gram pw M) (fun a => zr (z a)) ∧
      accept (gram pw M) (fun a => zr (z a)) ≤ 1 := by
  let u := fun a => ((zr (z a) : ℝ) : ℂ)
  have he : (qform (gram pw M) u).re = accept (gram pw M) (fun a => zr (z a)) :=
    qform_real _ _
  have hG := gram_isPiEffect pw hpw M hM
  rw [← he]
  refine ⟨hG.nonneg u, (hG.le u).trans ?_⟩
  have hu : ∀ a, ‖u a‖^2 = 1 := by
    intro a
    dsimp [u]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, zr_mul_self]
  simp only [hu,mul_one,hw,le_refl]

/-- The uniform Wyner simulator applies to every physical one-query effect
on the actual decoded alphabet. Truncation only changes unreachable paths. -/
theorem quadratic_wyner_risk_admitted (ν : (ι → Bool) → ℝ)
    (hν0 : ∀ z, 0 ≤ ν z) (hν1 : ∑ z, ν z = 1)
    (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (ε : ℝ) (hε : 0 < ε)
    (q : ℕ) (hq : 0 < q) (s : ℝ) (hs : wynerGen ν < s)
    (η : ℝ) (hbudget :
      ((Real.pi ^ 2 * ((2 : ℕ) : ℝ) ^ 2 / 2) / (2 * gam 2 τ) +
          s / (etaC 2 τ ^ 2 * w0C (Real.pi ^ 2 * ((2 : ℕ) : ℝ) ^ 2 / 2) 2 τ)) / q
          + τ / ε ^ 2 + ε ^ 2 ≤ η) :
    oneQuerySignRiskAt ν η q := by
  intro pw hpw hw M hM
  let f := fun z : ι → Bool => accept (gram pw M) (fun a => zr (z a))
  obtain ⟨t, hquery, htail⟩ :=
    route1_wyner_general ν hν0 hν1 f (compressed_sign_effect_unit pw hpw hw M hM)
      2 (by decide) (compressed_sign_effect_degree pw M) τ hτ hτ1 ε hε q hq s hs
  refine ⟨boundedClippedTree q t, bounded_clipped_tree_fits q t, ?_⟩
  change (∑ z, ν z * (f z - evaluateSignTree z (boundedClippedTree q t))^2) ≤ η
  have hclip (z : ι → Bool) := bounded_clipped_tree_evaluates t z q (hquery z)
  simp_rw [hclip]
  calc
    _ ≤ ∑ z, ν z * (ε^2 + (if ε < |f z - t.eval z| then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro z _
      have hz := compressed_sign_effect_unit pw hpw hw M hM z
      exact mul_le_mul_of_nonneg_left (clipped_squared_loss_le _ _ _ hz.1 hz.2 hε.le) (hν0 z)
    _ = ε^2 + ∑ z, ν z * (if ε < |f z - t.eval z| then 1 else 0) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hν1, one_mul]
    _ ≤ η := by linarith

end
end Nightfall.GEv6.Mix
