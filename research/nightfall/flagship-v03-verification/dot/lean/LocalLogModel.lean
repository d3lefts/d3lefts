import ShiftedResidue
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Complex Filter Topology Metric Set
open scoped BigOperators
namespace Nightfall.PrimeZeta

theorem analyticAt_has_local_primitive {G : ℂ → ℂ} {s : ℂ} (hG : AnalyticAt ℂ G s) :
    ∃ r > 0, ∃ H : ℂ → ℂ, AnalyticAt ℂ H s ∧
      ∀ z ∈ ball s r, HasDerivAt H (G z) z := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hG.eventually_analyticAt
  have hd : DifferentiableOn ℂ G (ball s r) := fun z hz =>
    (hball z hz).differentiableAt.differentiableWithinAt
  obtain ⟨H,hH⟩ := hd.isExactOn_ball
  have hdH : DifferentiableOn ℂ H (ball s r) := fun z hz =>
    (hH z hz).differentiableAt.differentiableWithinAt
  exact ⟨r,hr,H,hdH.analyticOnNhd isOpen_ball s (mem_ball_self hr),hH⟩

/-- On a slit disk the same normalized derivative has a logarithmic primitive
whose analytic part extends across the center. This asserts local existence
for the continued derivative; it does not encode a global path of charts. -/
theorem shiftedPrimeSeries_slit_primitive (s : ℂ) (hs : s.im ≠ 0)
    (a : ℝ) (ha : 0 < a) (hsa : a < (s+1).re) (N : ℕ) (hN : 2 ≤ (N : ℝ)*a) :
    ∃ r > 0, ∃ H : ℂ → ℂ, AnalyticAt ℂ H s ∧
    ∀ z ∈ ball s r, z-s ∈ slitPlane →
      HasDerivAt (fun u => (∑ m ∈ Finset.range N, scaledResidue (s+1) m) * log (u-s) + H u)
        (continuedNormalizedDerivative z) z := by
  obtain ⟨G,hG,heq⟩ := shiftedPrimeSeries_to_local_residue s hs a ha hsa N hN
  obtain ⟨r,hr,H,hH,hHG⟩ := analyticAt_has_local_primitive hG
  obtain ⟨t,ht,htb⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp heq)
  refine ⟨min r t,lt_min hr ht,H,hH,?_⟩
  intro z hz hslit
  have hzR : z ∈ ball s r := ball_subset_ball (min_le_left _ _) hz
  have hzT : z ∈ ball s t := ball_subset_ball (min_le_right _ _) hz
  have hz0 : z ≠ s := fun hh => slitPlane_ne_zero hslit (sub_eq_zero.mpr hh)
  have hder : HasDerivAt (fun u : ℂ => log (u-s)) (z-s)⁻¹ z := by
    simpa only [mul_one, Function.comp_def, id_eq] using
      (hasDerivAt_log hslit).comp z ((hasDerivAt_id z).sub_const s)
  have h := (hder.const_mul (∑ m ∈ Finset.range N, scaledResidue (s+1) m)).add (hHG z hzR)
  rw [htb z hzT hz0, div_eq_mul_inv]
  change HasDerivAt ((fun u => (∑ m ∈ Finset.range N, scaledResidue (s+1) m) * log (u-s)) + H) _ z
  exact h

/-- A punctured derivative germ vanishes as an obstruction exactly when it
has a holomorphic primitive across the center. -/
theorem has_holomorphic_primitive_iff_extension (D : ℂ → ℂ) (s : ℂ) :
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F s ∧
        ∀ᶠ z in 𝓝[≠] s, HasDerivAt F (D z) z) ↔ HasHolomorphicExtensionAt D s := by
  constructor
  · rintro ⟨F,hF,hD⟩
    exact ⟨deriv F,hF.deriv,hD.mono (fun _ hz => hz.deriv.symm)⟩
  · rintro ⟨G,hG,hD⟩
    obtain ⟨r,hr,F,hF,hFG⟩ := analyticAt_has_local_primitive hG
    refine ⟨F,hF,?_⟩
    have hb : ∀ᶠ z in 𝓝[≠] s, z ∈ ball s r :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds s hr)
    filter_upwards [hb,hD] with z hz he
    rw [he]
    exact hFG z hz

#print axioms shiftedPrimeSeries_slit_primitive
#print axioms has_holomorphic_primitive_iff_extension
end Nightfall.PrimeZeta
