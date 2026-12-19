import LocalLogModel
import ResidueClassification

open Complex Filter Topology Metric Set
open scoped BigOperators
namespace Nightfall.PrimeZeta

/-- A local analytic lift of the derivative continuation, undoing the
normalization of the actual shifted series. This is a local germ predicate;
it does not specify an access path or a globally single-valued branch. -/
def HasShiftedHolomorphicLocalLift (s : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticAt ℂ F s ∧
    ∀ᶠ z in 𝓝[≠] s,
      HasDerivAt (fun u => (F u - shiftedH u)/u) (continuedNormalizedDerivative z) z

theorem shiftedLocalLift_iff_derivative_extension (s : ℂ) (hs : s ≠ 0) (hr : -1 < s.re) :
    HasShiftedHolomorphicLocalLift s ↔ HasHolomorphicExtensionAt continuedNormalizedDerivative s := by
  have hH : AnalyticAt ℂ shiftedH s := analyticAt_shiftRemainder_tsum s hr
  rw [← has_holomorphic_primitive_iff_extension]
  constructor
  · rintro ⟨F,hF,hD⟩
    exact ⟨_, (hF.sub hH).div analyticAt_id hs, hD⟩
  · rintro ⟨P,hP,hD⟩
    let F : ℂ → ℂ := fun u => u * P u + shiftedH u
    refine ⟨F, (analyticAt_id.mul hP).add hH, ?_⟩
    have he : ∀ᶠ z in 𝓝[≠] s, z ≠ 0 := eventually_ne_nhdsWithin hs
    filter_upwards [he,hD] with z hz hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hz] with u hu
    change (u * P u + shiftedH u - shiftedH u) / u = P u
    rw [add_sub_cancel_right]
    field_simp

theorem shiftedPrimeSeries_local_lift_iff_residue_zero (s : ℂ) (hs : s.im ≠ 0)
    (a : ℝ) (ha : 0 < a) (hsa : a < (s+1).re) (N : ℕ) (hN : 2 ≤ (N:ℝ)*a) :
    HasShiftedHolomorphicLocalLift s ↔ (∑ m ∈ Finset.range N, scaledResidue (s+1) m) = 0 := by
  have hne : s ≠ 0 := by intro e; simp [e] at hs
  have hreal : -1 < s.re := by simp only [add_re,one_re] at hsa; linarith
  rw [shiftedLocalLift_iff_derivative_extension s hne hreal, normalizedDerivative_removable_iff s hs a ha hsa N hN]

theorem shiftedPrimeSeries_local_lift_iff_not_squarefree_of_RH (hRH : RiemannHypothesis)
    (s : ℂ) (hs : s.im ≠ 0) (a : ℝ) (ha : 0 < a) (hsa : a < (s+1).re)
    (N : ℕ) (hN : 2 ≤ (N:ℝ)*a) (n : ℕ) (hn : n ≠ 0)
    (hz : riemannZeta ((n:ℂ)*(s+1)) = 0) :
    HasShiftedHolomorphicLocalLift s ↔ ¬Squarefree n := by
  have hne : s ≠ 0 := by intro e; simp [e] at hs
  have hreal : -1 < s.re := by simp only [add_re,one_re] at hsa; linarith
  rw [shiftedLocalLift_iff_derivative_extension s hne hreal,
    normalizedDerivative_removable_iff_not_squarefree_of_RH hRH s hs a ha hsa N hN n hn hz]

#print axioms shiftedPrimeSeries_local_lift_iff_residue_zero
#print axioms shiftedPrimeSeries_local_lift_iff_not_squarefree_of_RH
end Nightfall.PrimeZeta
