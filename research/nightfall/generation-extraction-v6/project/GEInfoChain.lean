import GEComponent

/-! Section 7.2(a,b,e): finite information chain rules for arbitrary
normalized latent-output laws, not just product decompositions.
Observations are deterministic maps of the output. Zero-mass cells and
zero-weight latent rows contribute zero, with no division-by-zero premise. -/
namespace Nightfall.GEv6
open Finset Real
section Observation
variable {X T Y : Type*} [Fintype X] [Fintype T] [Fintype Y] [DecidableEq Y]

noncomputable def observationRows (c : X → Y) (Q : T → X → ℝ) : T → Y → ℝ :=
  fun t => sliceMass c (Q t)

theorem observation_mixture (c : X → Y) (w : T → ℝ) (Q : T → X → ℝ) :
    mixture w (observationRows c Q) = sliceMass c (mixture w Q) := by
  classical
  funext y
  unfold observationRows mixture sliceMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : c x = y <;> simp [h]

noncomputable def childWeight (c : X → Y) (w : T → ℝ) (Q : T → X → ℝ)
    (y : Y) (t : T) : ℝ :=
  w t * sliceMass c (Q t) y / sliceMass c (mixture w Q) y

noncomputable def childRow (c : X → Y) (Q : T → X → ℝ) (y : Y) (t : T) : X → ℝ :=
  conditionalMass c (Q t) y

theorem child_weight_total (c : X → Y) (w : T → ℝ) (Q : T → X → ℝ) (y : Y)
    (hy : sliceMass c (mixture w Q) y ≠ 0) :
    ∑ t, childWeight c w Q y t = 1 := by
  unfold childWeight
  rw [← Finset.sum_div]
  change mixture w (observationRows c Q) y / sliceMass c (mixture w Q) y = 1
  rw [observation_mixture]
  exact div_self hy

/-- Multiplication by the observation mass recovers the exact joint mass
of latent and observation, even when that observation is impossible. -/
theorem child_weight_scale (c : X → Y) (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t x, 0 ≤ Q t x) (y : Y) (t : T) :
    sliceMass c (mixture w Q) y * childWeight c w Q y t =
      w t * sliceMass c (Q t) y := by
  unfold childWeight
  by_cases hy : sliceMass c (mixture w Q) y = 0
  · rw [hy, zero_mul]
    have hl : w t * sliceMass c (Q t) y ≤ ∑ s, w s * sliceMass c (Q s) y :=
      Finset.single_le_sum (fun s _ => mul_nonneg (hw s) (slice_nonneg c (Q s) (hQ s) y))
        (Finset.mem_univ t)
    change w t * sliceMass c (Q t) y ≤ mixture w (observationRows c Q) y at hl
    rw [observation_mixture, hy] at hl
    exact (le_antisymm hl (mul_nonneg (hw t) (slice_nonneg c (Q t) (hQ t) y))).symm
  · field_simp

/-- Conditioning the mixture on the observed value agrees with the
Bayes-updated mixture of latent-conditioned output rows. -/
theorem child_output_mixture (c : X → Y) (w : T → ℝ) (Q : T → X → ℝ)
    (hQ : ∀ t x, 0 ≤ Q t x) (y : Y) :
    mixture (childWeight c w Q y) (childRow c Q y) =
      conditionalMass c (mixture w Q) y := by
  classical
  funext x
  unfold mixture childWeight childRow conditionalMass
  have hterm (t : T) :
      (w t * sliceMass c (Q t) y / sliceMass c (mixture w Q) y) *
        ((if c x = y then Q t x else 0) / sliceMass c (Q t) y) =
      (if c x = y then w t * Q t x else 0) / sliceMass c (mixture w Q) y := by
    change (w t * sliceMass c (Q t) y / sliceMass c (mixture w Q) y) *
      conditionalMass c (Q t) y x = _
    rw [show (w t * sliceMass c (Q t) y / sliceMass c (mixture w Q) y) *
      conditionalMass c (Q t) y x =
      (w t * (sliceMass c (Q t) y * conditionalMass c (Q t) y x)) /
        sliceMass c (mixture w Q) y by ring]
    rw [slice_times_conditional c (Q t) (hQ t)]
    by_cases h : c x = y <;> simp [h]
  rw [Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.sum_div]
  congr 1
  by_cases h : c x = y <;> simp [h]

/-- Mutual information chain for an arbitrary finite latent and deterministic
output observation: the initial information equals the information extracted
by the observation plus expected residual information about the same latent. -/
theorem finite_observation_info_chain (c : X → Y) (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t x, 0 ≤ Q t x) :
    generatorInfo w Q = generatorInfo w (observationRows c Q) +
      ∑ y, sliceMass c (mixture w Q) y *
        generatorInfo (childWeight c w Q y) (childRow c Q y) := by
  classical
  have hmix : ∀ x, 0 ≤ mixture w Q x := fun x =>
    Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (hQ t x)
  have hE := entropy_coarsening c (mixture w Q) hmix
  have hrow (t : T) : entropy (Q t) = entropy (observationRows c Q t) +
      ∑ y, sliceMass c (Q t) y * entropy (childRow c Q y t) :=
    entropy_coarsening c (Q t) (hQ t)
  have hsum :
      (∑ t, w t * entropy (Q t)) =
        (∑ t, w t * entropy (observationRows c Q t)) +
          ∑ y, ∑ t, w t * sliceMass c (Q t) y * entropy (childRow c Q y t) := by
    rw [Finset.sum_congr rfl (fun t _ => congrArg (fun a => w t * a) (hrow t))]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm (f := fun t y => w t * sliceMass c (Q t) y *
      entropy (childRow c Q y t))]
  have hchild (y : Y) :
      sliceMass c (mixture w Q) y * generatorInfo (childWeight c w Q y) (childRow c Q y) =
      sliceMass c (mixture w Q) y * entropy (conditionalMass c (mixture w Q) y) -
        ∑ t, w t * sliceMass c (Q t) y * entropy (childRow c Q y t) := by
    unfold generatorInfo
    rw [child_output_mixture c w Q hQ y, mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [← mul_assoc, child_weight_scale c w Q hw hQ y t]
  unfold generatorInfo at *
  rw [observation_mixture, hE, hsum,
    Finset.sum_congr rfl (fun y _ => hchild y), Finset.sum_sub_distrib]
  ring

end Observation

section Latent
variable {X T K : Type*} [Fintype X] [Fintype T] [Fintype K] [DecidableEq K]

noncomputable def coarsenedRows (c : T → K) (w : T → ℝ) (Q : T → X → ℝ) : K → X → ℝ :=
  fun k => mixture (conditionalMass c w k) Q

theorem latent_coarsening_mixture (c : T → K) (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) :
    mixture (sliceMass c w) (coarsenedRows c w Q) = mixture w Q := by
  funext x
  unfold mixture coarsenedRows
  exact conditional_expectation_sum c w (fun t => Q t x) hw

/-- For a deterministic coarsening K of the latent Theta and any output
Y, I(Theta;Y) = I(K;Y) + E_K I(Theta;Y|K), without assuming K is itself
observable from Y. This is the exact per-read common/within-component split. -/
theorem finite_latent_info_chain (c : T → K) (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) :
    generatorInfo w Q =
      generatorInfo (sliceMass c w) (coarsenedRows c w Q) +
        ∑ k, sliceMass c w k * generatorInfo (conditionalMass c w k) Q := by
  classical
  have he := conditional_expectation_sum c w (fun t => entropy (Q t)) hw
  unfold generatorInfo
  rw [latent_coarsening_mixture c w Q hw]
  change entropy (mixture w Q) - ∑ t, w t * entropy (Q t) =
    entropy (mixture w Q) -
      (∑ k, sliceMass c w k * entropy (coarsenedRows c w Q k)) +
      ∑ k, sliceMass c w k *
        (entropy (coarsenedRows c w Q k) -
          ∑ t, conditionalMass c w k t * entropy (Q t))
  simp only [mul_sub, Finset.sum_sub_distrib, he]
  ring

end Latent
end Nightfall.GEv6
