import GEInfoTree

namespace Nightfall.GEv6
open Finset
noncomputable section

section Processing
variable {X T Y K : Type*} [Fintype X] [Fintype T] [Fintype Y] [Fintype K]
  [DecidableEq Y] [DecidableEq K]

/-- Coarsening the recorded observation cannot increase information
about the original latent, including at zero-mass read outcomes. -/
theorem generatorInfo_observation_le (c : X → Y) (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t x, 0 ≤ Q t x) :
    generatorInfo w (observationRows c Q) ≤ generatorInfo w Q := by
  rw [finite_observation_info_chain c w Q hw hQ]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro y _
  have hy : 0 ≤ sliceMass c (mixture w Q) y :=
    slice_nonneg c (mixture w Q)
      (fun x => Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (hQ s x)) y
  by_cases hz : sliceMass c (mixture w Q) y = 0
  · simp [hz]
  · exact mul_nonneg hy (generatorInfo_nonnegative _ _
      (child_weight_nonnegative c w Q hw hQ y) (child_weight_total c w Q y hz)
      (child_row_nonnegative c Q hQ y))

/-- Forgetting part of the latent cannot increase its information
about the same observed output. -/
theorem generatorInfo_latent_coarsening_le (c : T → K) (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t x, 0 ≤ Q t x) :
    generatorInfo (sliceMass c w) (coarsenedRows c w Q) ≤ generatorInfo w Q := by
  rw [finite_latent_info_chain c w Q hw]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro k _
  have hk : 0 ≤ sliceMass c w k := slice_nonneg c w hw k
  by_cases hz : sliceMass c w k = 0
  · simp [hz]
  · apply mul_nonneg hk
    apply generatorInfo_nonnegative _ _ _ (conditional_total c w k hz) hQ
    intro t
    unfold conditionalMass
    apply div_nonneg _ hk
    split <;> simp_all
end Processing

section TwoBlocks
variable {T A B : Type*} [Fintype T] [Fintype A] [Fintype B] [DecidableEq B]

/-- Refine the latent by a conditionally independent second block. -/
def blockLatentWeight (w : T → ℝ) (PB : T → B → ℝ) : T × B → ℝ :=
  fun tb => w tb.1 * PB tb.1 tb.2

def blockLatentRow (PA : T → A → ℝ) : T × B → A → ℝ := fun tb => PA tb.1

theorem normalized_block_latent_mixture (w : T → ℝ) (PA : T → A → ℝ)
    (PB : T → B → ℝ) (hB : ∀ t, ∑ b, PB t b = 1) :
    mixture (blockLatentWeight w PB) (blockLatentRow PA) = mixture w PA := by
  classical
  funext a
  unfold mixture blockLatentWeight blockLatentRow
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  calc
    (∑ b, (w t * PB t b) * PA t a) = (∑ b, PB t b) * (w t * PA t a) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hB t, one_mul]

/-- In a product mixture the second block, viewed as a latent for the first,
cannot carry more information than the actual product-generating latent. -/
theorem product_generator_read_sandwich (w : T → ℝ) (PA : T → A → ℝ)
    (PB : T → B → ℝ) (hw : ∀ t, 0 ≤ w t) (hA : ∀ t a, 0 ≤ PA t a)
    (hB : ∀ t b, 0 ≤ PB t b) (hB1 : ∀ t, ∑ b, PB t b = 1) :
    generatorInfo (sliceMass Prod.snd (blockLatentWeight w PB))
      (coarsenedRows Prod.snd (blockLatentWeight w PB) (blockLatentRow PA)) ≤
    generatorInfo w PA := by
  classical
  have h := generatorInfo_latent_coarsening_le Prod.snd (blockLatentWeight w PB)
    (blockLatentRow PA) (fun z => mul_nonneg (hw z.1) (hB z.1 z.2))
    (fun z a => hA z.1 a)
  have he :
      generatorInfo (blockLatentWeight w PB) (blockLatentRow PA) =
        generatorInfo w PA := by
    unfold generatorInfo
    rw [normalized_block_latent_mixture w PA PB hB1]
    congr 1
    unfold blockLatentWeight blockLatentRow
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    calc
      (∑ b, (w t * PB t b) * entropy (PA t)) =
          (∑ b, PB t b) * (w t * entropy (PA t)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hB1 t, one_mul]
  simpa only [he] using h
/-- The induced two-block generator describes the actual joint probabilities,
not a separately postulated conditional law. -/
theorem coarsened_block_recovers_joint (w : T → ℝ) (PA : T → A → ℝ)
    (PB : T → B → ℝ) (hw : ∀ t, 0 ≤ w t) (hB : ∀ t b, 0 ≤ PB t b)
    (a : A) (b : B) :
    sliceMass Prod.snd (blockLatentWeight w PB) b *
      coarsenedRows Prod.snd (blockLatentWeight w PB) (blockLatentRow PA) b a =
    ∑ t, (w t * PB t b) * PA t a := by
  classical
  have hmass (tb : T × B) : 0 ≤ blockLatentWeight w PB tb :=
    mul_nonneg (hw tb.1) (hB tb.1 tb.2)
  unfold coarsenedRows mixture blockLatentRow
  rw [Finset.mul_sum]
  simp only [← mul_assoc,
    slice_times_conditional Prod.snd (blockLatentWeight w PB) hmass]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  simp [blockLatentWeight, ite_mul]

end TwoBlocks

end
end Nightfall.GEv6
