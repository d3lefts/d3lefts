import ShiftedTail
import SourceIdentity

open Complex Filter Topology
open scoped BigOperators
namespace Nightfall.PrimeZeta

noncomputable def shiftedH (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, shiftRemainder p.val s

/-- Normalize before taking the derivative, so the shifted local logarithmic
coefficient equals the residue, not its product by the source coordinate. -/
noncomputable def normalizedShiftedPrimeSeries (s : ℂ) : ℂ :=
  (shiftedPrimeSeries s - shiftedH s) / s

noncomputable def continuedNormalizedDerivative (s : ℂ) : ℂ :=
  mobiusLogDerivSeries (s+1)

theorem normalizedShiftedPrimeSeries_eq (s : ℂ) (hs : 0 < s.re) :
    normalizedShiftedPrimeSeries s = primeSeries (s+1) := by
  have hne : s ≠ 0 := by intro h; simp [h] at hs
  rw [normalizedShiftedPrimeSeries, shiftedPrimeSeries_split s hs]
  change (s * primeSeries (s+1) + shiftedH s - shiftedH s) / s = _
  rw [add_sub_cancel_right]
  field_simp

theorem continuedNormalizedDerivative_eq_initial (s : ℂ) (hs : 0 < s.re) :
    continuedNormalizedDerivative s = deriv normalizedShiftedPrimeSeries s := by
  have he : normalizedShiftedPrimeSeries =ᶠ[𝓝 s] fun w => primeSeries (w+1) := by
    have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hU.mem_nhds hs] with w hw
    exact normalizedShiftedPrimeSeries_eq w hw
  rw [he.deriv_eq, deriv_comp_add_const, continuedNormalizedDerivative,
    deriv_primeSeries_eq_mobiusLogDerivSeries _ (by simp; linarith)]

/-- The genuine shifted prime series determines this derivative in its
initial half-plane, and here is the local Laurent coefficient of that same
derivative continuation at a non-real point of the open first strip. -/
theorem shiftedPrimeSeries_to_local_residue (s : ℂ) (hs : s.im ≠ 0)
    (a : ℝ) (ha : 0 < a) (hsa : a < (s+1).re) (N : ℕ)
    (hN : 2 ≤ (N : ℝ) * a) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G s ∧
      ∀ᶠ z in 𝓝[≠] s, continuedNormalizedDerivative z =
        (∑ m ∈ Finset.range N, scaledResidue (s+1) m) / (z-s) + G z := by
  obtain ⟨G,hG,he⟩ := mobiusLogDerivSeries_local (s+1) (by simpa) a ha hsa N hN
  have htr : Tendsto (fun z : ℂ => z+1) (𝓝[≠] s) (𝓝[≠] (s+1)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact (continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z ≠ s := hz
      exact fun hh => hz' (add_right_cancel hh)
  have htrA : AnalyticAt ℂ (fun z : ℂ => z+1) s := by fun_prop
  refine ⟨fun z => G (z+1), (AnalyticAt.comp (g := G) (f := fun z : ℂ => z+1) hG htrA), ?_⟩
  filter_upwards [htr.eventually he] with z hz
  simpa [continuedNormalizedDerivative] using hz

/-- Existence of a holomorphic representative of the punctured germ. -/
def HasHolomorphicExtensionAt (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h a ∧ f =ᶠ[𝓝[≠] a] h

theorem pole1_removable_iff (f G : ℂ → ℂ) (a R : ℂ)
    (hG : AnalyticAt ℂ G a) (hlocal : ∀ᶠ z in 𝓝[≠] a, f z = R / (z-a) + G z) :
    HasHolomorphicExtensionAt f a ↔ R = 0 := by
  constructor
  · rintro ⟨h,hh,he⟩
    have hzero (g : ℂ → ℂ) (hg : AnalyticAt ℂ g a) :
        Tendsto (fun z => (z-a)*g z) (𝓝[≠] a) (𝓝 0) := by
      have hab : ContinuousAt (fun z => (z-a)*g z) a := (continuousAt_id.sub continuousAt_const).mul hg.continuousAt
      simpa using hab.tendsto.mono_left nhdsWithin_le_nhds
    have hR : Tendsto (fun z => R + (z-a)*G z) (𝓝[≠] a) (𝓝 R) := by
      simpa using (tendsto_const_nhds (x := R)).add (hzero G hG)
    have heq : (fun z => R + (z-a)*G z) =ᶠ[𝓝[≠] a] fun z => (z-a)*h z := by
      filter_upwards [he,hlocal,self_mem_nhdsWithin] with z h1 h2 hz
      have hz' : z ≠ a := hz
      rw [← h1,h2,mul_add,mul_div_cancel₀ _ (sub_ne_zero.mpr hz')]
    exact tendsto_nhds_unique hR ((hzero h hh).congr' heq.symm)
  · intro hr
    exact ⟨G,hG, by simpa [hr, Filter.EventuallyEq] using hlocal⟩

theorem normalizedDerivative_removable_iff (s : ℂ) (hs : s.im ≠ 0)
    (a : ℝ) (ha : 0 < a) (hsa : a < (s+1).re) (N : ℕ) (hN : 2 ≤ (N : ℝ)*a) :
    HasHolomorphicExtensionAt continuedNormalizedDerivative s ↔
      (∑ m ∈ Finset.range N, scaledResidue (s+1) m) = 0 := by
  obtain ⟨G,hG,he⟩ := shiftedPrimeSeries_to_local_residue s hs a ha hsa N hN
  exact pole1_removable_iff _ G _ _ hG he

/-- Single dependency-closed statement joining the literal initial series,
the continued derivative of its normalization, and the local residue. -/
theorem shiftedPrimeSeries_residue_bridge (s : ℂ) (hs : s.im ≠ 0)
    (a : ℝ) (ha : 0 < a) (hsa : a < (s+1).re) (N : ℕ) (hN : 2 ≤ (N : ℝ)*a) :
    (∀ z : ℂ, 0 < z.re →
      continuedNormalizedDerivative z = deriv normalizedShiftedPrimeSeries z) ∧
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G s ∧
      ∀ᶠ z in 𝓝[≠] s, continuedNormalizedDerivative z =
        (∑ m ∈ Finset.range N, scaledResidue (s+1) m) / (z-s) + G z :=
  ⟨continuedNormalizedDerivative_eq_initial, shiftedPrimeSeries_to_local_residue s hs a ha hsa N hN⟩

#print axioms shiftedPrimeSeries_residue_bridge
#print axioms continuedNormalizedDerivative_eq_initial
#print axioms normalizedDerivative_removable_iff
end Nightfall.PrimeZeta
