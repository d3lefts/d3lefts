import GETaskPricingEvent

namespace Nightfall.GEv6.TaskPricing
open Finset
noncomputable section

theorem binary_kl_as_known (a b : ℝ) : binaryKL a b = Nightfall.GEv6.Extraction.klBin a b := by
  unfold binaryKL bernoulliKLSplit Nightfall.GEv6.Extraction.klBin
  ring

/-- Monotonicity in the observed success probability above the reference
success, including the probability-one endpoint by continuity. -/
theorem binary_kl_mono_success (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    MonotoneOn (fun a => binaryKL a q) (Set.Icc q 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q 1)
    (f' := fun a => (Real.log a - Real.log q) -
      (Real.log (1-a) - Real.log (1-q)))
  · have he (a : ℝ) : binaryKL a q = a * Real.log a - a * Real.log q +
        ((1-a) * Real.log (1-a) - (1-a)*Real.log (1-q)) := by
      unfold binaryKL bernoulliKLSplit
      ring
    simp_rw [he]
    refine Continuous.continuousOn (Continuous.add ?_ ?_)
    · exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)
    · exact (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
        ((continuous_const.sub continuous_id).mul continuous_const)
  · intro a ha
    rw [interior_Icc] at ha
    have ha0 : 0 < a := hq.trans ha.1
    have ha1 : 0 < 1-a := sub_pos.mpr ha.2
    have hsub : HasDerivAt (fun x : ℝ => 1-x) (-1) a := by
      have h := (hasDerivAt_const a (1:ℝ)).sub (hasDerivAt_id a)
      convert h using 1
      · ext x; rfl
      · norm_num
    have h₁ := Real.hasDerivAt_mul_log ha0.ne'
    have h₂ := (Real.hasDerivAt_mul_log ha1.ne').comp a hsub
    have h₃ := (hasDerivAt_id a).mul_const (Real.log q)
    have h₄ := hsub.mul_const (Real.log (1-q))
    have h := (h₁.sub h₃).add (h₂.sub h₄)
    apply HasDerivAt.hasDerivWithinAt
    convert h using 1
    · ext x
      unfold binaryKL bernoulliKLSplit
      simp [Function.comp_def]
      ring
    · ring
  · intro a ha
    rw [interior_Icc] at ha
    exact sub_nonneg.mpr (by
      have hl := Real.log_le_log hq ha.1.le
      have hr := Real.log_le_log (sub_pos.mpr ha.2) (sub_le_sub_left ha.1.le 1)
      linarith)

variable {X Z : Type*} [Fintype X] [Nonempty X] [Fintype Z] [DecidableEq X]

/-- Given a fixed-size, potentially center-dependent slice, independence
and a uniform output give the same success ratio at every center. -/
theorem uniform_independent_event_mass (T : Z → Finset X)
    (m : ℕ) (hT : ∀ z, (T z).card = m)
    (q : Z → ℝ) (hq : ∑ z, q z = 1) :
    eventMass (fun v : X × Z => decide (v.1 ∈ T v.2)) true
      (fun v => q v.2 / (Fintype.card X : ℝ)) = m / (Fintype.card X : ℝ) := by
  unfold eventMass
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h (z : Z) :
      (∑ x : X, eventPart (fun v : X × Z => decide (v.1 ∈ T v.2)) true
        (fun v => q v.2 / (Fintype.card X : ℝ)) (x,z)) =
        (m : ℝ) * (q z / (Fintype.card X : ℝ)) := by
    simp only [eventPart, decide_eq_true_eq, ← Finset.sum_filter]
    have hT' : (univ.filter (· ∈ T z) : Finset X) = T z := by ext x; simp
    rw [hT']
    simp [hT,nsmul_eq_mul]
  simp_rw [h]
  rw [← Finset.mul_sum, ← Finset.sum_div, hq]
  ring

theorem padded_event_mass_ge (S T : Z → Finset X) (hST : ∀ z, S z ⊆ T z)
    (P : X × Z → ℝ) (hP : ∀ v, 0 ≤ P v) :
    eventMass (fun v : X × Z => decide (v.1 ∈ S v.2)) true P ≤
      eventMass (fun v : X × Z => decide (v.1 ∈ T v.2)) true P := by
  unfold eventMass
  apply Finset.sum_le_sum
  intro v _
  by_cases hS : v.1 ∈ S v.2
  · have hT := hST _ hS
    simp [eventPart,hS,hT]
  · by_cases hT : v.1 ∈ T v.2 <;> simp [eventPart,hS,hT,hP]

end
end Nightfall.GEv6.TaskPricing
