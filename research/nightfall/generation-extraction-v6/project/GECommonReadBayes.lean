import GECommonReadEntropy
import GEInfoChain

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {X T K Y : Type*} [Fintype X] [Fintype T] [Fintype K] [Fintype Y]
  [DecidableEq K] [DecidableEq Y]

/-- The joint mass of a deterministic latent label and the actual read. -/
def commonReadJoint (ct : T → K) (c : X → Y) (w : T → ℝ) (Q : T → X → ℝ) :
    K × Y → ℝ := fun ky =>
  sliceMass ct (fun t => w t * observationRows c Q t ky.2) ky.1

theorem commonReadJoint_nonnegative (ct : T → K) (c : X → Y) (w : T → ℝ)
    (Q : T → X → ℝ) (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t x, 0 ≤ Q t x) :
    ∀ ky, 0 ≤ commonReadJoint ct c w Q ky := by
  intro ky
  exact slice_nonneg ct _ (fun t => mul_nonneg (hw t) (slice_nonneg c (Q t) (hQ t) ky.2)) ky.1

theorem commonReadJoint_fst (ct : T → K) (c : X → Y) (w : T → ℝ)
    (Q : T → X → ℝ) (hQ : ∀ t, w t ≠ 0 → ∑ x, Q t x = 1) :
    sliceMass Prod.fst (commonReadJoint ct c w Q) = sliceMass ct w := by
  classical
  have total (t : T) (ht : w t ≠ 0) : (∑ y, observationRows c Q t y) = 1 := by
    unfold observationRows sliceMass
    rw [Finset.sum_comm]
    simpa using hQ t ht
  funext k
  unfold sliceMass
  rw [Fintype.sum_prod_type]
  have houter (j : K) :
      (∑ y : Y, if j = k then commonReadJoint ct c w Q (j,y) else 0) =
        if j = k then ∑ y : Y, commonReadJoint ct c w Q (j,y) else 0 := by
    by_cases h : j = k <;> simp [h]
  simp_rw [houter]
  simp only [Finset.sum_ite_eq', mem_univ, ite_true]
  change (∑ y, commonReadJoint ct c w Q (k,y)) = _
  unfold commonReadJoint sliceMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : w t = 0
  · simp [ht]
  · by_cases h : ct t = k
    · simp [h, ← Finset.mul_sum, total t ht]
    · simp [h]

theorem commonReadJoint_snd (ct : T → K) (c : X → Y) (w : T → ℝ)
    (Q : T → X → ℝ) :
    sliceMass Prod.snd (commonReadJoint ct c w Q) = sliceMass c (mixture w Q) := by
  classical
  rw [← observation_mixture]
  funext y
  unfold sliceMass
  rw [Fintype.sum_prod_type]
  have houter (k : K) :
      (∑ a : Y, if a = y then commonReadJoint ct c w Q (k,a) else 0) =
        commonReadJoint ct c w Q (k,y) := by simp
  simp_rw [houter]
  unfold commonReadJoint sliceMass mixture
  rw [Finset.sum_comm]
  simp

/-- The posterior common label really is the coarsening of the Bayes-updated
latent weights, not a separately chosen conditional distribution. -/
theorem commonReadJoint_conditional_snd (ct : T → K) (c : X → Y) (w : T → ℝ)
    (Q : T → X → ℝ) (y : Y) :
    sliceMass Prod.fst (conditionalMass Prod.snd (commonReadJoint ct c w Q) y) =
      sliceMass ct (childWeight c w Q y) := by
  classical
  funext k
  unfold sliceMass
  rw [Fintype.sum_prod_type]
  have houter (j : K) :
      (∑ a : Y, if j = k then
        conditionalMass Prod.snd (commonReadJoint ct c w Q) y (j,a) else 0) =
          if j = k then commonReadJoint ct c w Q (j,y) /
            sliceMass c (mixture w Q) y else 0 := by
    by_cases h : j = k
    · simp [h, conditionalMass, commonReadJoint_snd, ← Finset.sum_div]
    · simp [h]
  simp_rw [houter]
  simp only [Finset.sum_ite_eq', mem_univ, ite_true]
  unfold commonReadJoint sliceMass childWeight observationRows
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : ct t = k <;> simp [h, sliceMass]

theorem commonReadJoint_conditional_fst (ct : T → K) (c : X → Y) (w : T → ℝ)
    (Q : T → X → ℝ) (hQ : ∀ t, w t ≠ 0 → ∑ x, Q t x = 1) (k : K) :
    sliceMass Prod.snd (conditionalMass Prod.fst (commonReadJoint ct c w Q) k) =
      coarsenedRows ct w (observationRows c Q) k := by
  classical
  funext y
  unfold sliceMass
  rw [Fintype.sum_prod_type]
  have hinner (j : K) :
      (∑ a : Y, if a = y then
        conditionalMass Prod.fst (commonReadJoint ct c w Q) k (j,a) else 0) =
          conditionalMass Prod.fst (commonReadJoint ct c w Q) k (j,y) := by simp
  simp_rw [hinner]
  unfold conditionalMass
  rw [commonReadJoint_fst ct c w Q hQ]
  rw [← Finset.sum_div]
  have hsum :
      (∑ j : K, if j = k then commonReadJoint ct c w Q (j,y) else 0) =
        commonReadJoint ct c w Q (k,y) := by simp
  rw [hsum]
  unfold commonReadJoint sliceMass coarsenedRows mixture conditionalMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : ct t = k
  · simp [h, sliceMass] <;> ring
  · simp [h]

/-- The loss of common-label entropy under the actual read is the information
about that label extracted by the read, including zero-probability outcomes. -/
theorem actual_common_read_entropy_drift (ct : T → K) (c : X → Y) (w : T → ℝ)
    (Q : T → X → ℝ) (hw : ∀ t, 0 ≤ w t) (hQ0 : ∀ t x, 0 ≤ Q t x)
    (hQ1 : ∀ t, w t ≠ 0 → ∑ x, Q t x = 1) :
    entropy (sliceMass ct w) -
      (∑ y, sliceMass c (mixture w Q) y *
        entropy (sliceMass ct (childWeight c w Q y))) =
    generatorInfo (sliceMass ct w) (coarsenedRows ct w (observationRows c Q)) := by
  have h := joint_read_entropy_drift (commonReadJoint ct c w Q)
    (commonReadJoint_nonnegative ct c w Q hw hQ0)
  simp only [commonReadJoint_fst ct c w Q hQ1, commonReadJoint_snd ct c w Q,
    commonReadJoint_conditional_snd ct c w Q,
    commonReadJoint_conditional_fst ct c w Q hQ1] at h
  unfold generatorInfo
  rw [latent_coarsening_mixture ct w _ hw, observation_mixture]
  exact h

end
end Nightfall.GEv6
