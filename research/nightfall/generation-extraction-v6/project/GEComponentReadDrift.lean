import GECommonReadBayes
import GETranscriptComponentLedger

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {X T K Y : Type*} [Fintype X] [Fintype T] [Fintype K] [Fintype Y]
  [DecidableEq K] [DecidableEq Y]

/-- The posterior within-component potential loses exactly the conditional
information revealed by this read, on a fixed generator and its actual
Bayesian descendants, rather than on separately optimized generators. -/
theorem actual_within_component_read_drift (x₀ : X) (cx : X → K) (ct : T → K)
    (c : X → Y) (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hQ0 : ∀ t x, 0 ≤ Q t x)
    (hQ1 : ∀ t, w t ≠ 0 → ∑ x, Q t x = 1)
    (hs : ∀ t x, w t * Q t x ≠ 0 → cx x = ct t) :
    (∑ k, sliceMass ct w k * generatorInfo (conditionalMass ct w k) Q) -
      (∑ y, sliceMass c (mixture w Q) y *
        (∑ k, sliceMass ct (childWeight c w Q y) k *
          generatorInfo (conditionalMass ct (childWeight c w Q y) k)
            (childRow c Q y))) =
    ∑ k, sliceMass ct w k *
      generatorInfo (conditionalMass ct w k) (observationRows c Q) := by
  classical
  have h := finite_observation_info_chain c w Q hw hQ0
  have hp := active_generator_component_split x₀ cx ct w Q hw hQ0 hQ1 hs
  have hc (y : Y) := literal_history_component_split x₀ cx ct c w Q hw hQ0 hs y
  dsimp only at hc
  rw [hp, Finset.sum_congr rfl (fun y _ =>
    congrArg (fun z => sliceMass c (mixture w Q) y * z) (hc y))] at h
  simp only [mul_add, Finset.sum_add_distrib] at h
  rw [finite_latent_info_chain ct w (observationRows c Q) hw] at h
  have hlabel := actual_common_read_entropy_drift ct c w Q hw hQ0 hQ1
  linarith

end
end Nightfall.GEv6
