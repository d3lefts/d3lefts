import ShiftedLocalLift

open Complex Filter Topology Metric Set
open scoped BigOperators
namespace Nightfall.PrimeZeta

/-- The local shifted branch model has leading logarithm z*M*log(z-s)
plus a holomorphic function. The derivative of its normalization is the
continuation of the derivative of the original normalized shifted series.
No RH parameter appears at this level. -/
theorem shiftedPrimeSeries_first_strip_model (s : ℂ) (hs : s.im ≠ 0)
    (a : ℝ) (ha : 0 < a) (hsa : a < (s+1).re) (N : ℕ) (hN : 2 ≤ (N:ℝ)*a) :
    (∀ z : ℂ, 0 < z.re → continuedNormalizedDerivative z = deriv normalizedShiftedPrimeSeries z) ∧
    ∃ r > 0, ∃ G : ℂ → ℂ, AnalyticAt ℂ G s ∧
      ∀ z ∈ ball s r, z-s ∈ slitPlane → z ≠ 0 →
        HasDerivAt (fun u => (u*(∑ m ∈ Finset.range N, scaledResidue (s+1) m)*log (u-s) +
          G u - shiftedH u) / u) (continuedNormalizedDerivative z) z := by
  refine ⟨continuedNormalizedDerivative_eq_initial, ?_⟩
  have hreal : -1 < s.re := by simp only [add_re,one_re] at hsa; linarith
  have hH : AnalyticAt ℂ shiftedH s := analyticAt_shiftRemainder_tsum s hreal
  obtain ⟨r,hr,H,hA,hder⟩ := shiftedPrimeSeries_slit_primitive s hs a ha hsa N hN
  refine ⟨r,hr,fun u => u*H u + shiftedH u,(analyticAt_id.mul hA).add hH,?_⟩
  intro z hz hsl hz0
  apply (hder z hz hsl).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz0] with u hu
  field_simp
  ring

#print axioms shiftedPrimeSeries_first_strip_model
end Nightfall.PrimeZeta
