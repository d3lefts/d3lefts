import GETranscriptCommon

namespace Nightfall.GEv6
open Finset
noncomputable section

variable {X T K Y : Type*} [Fintype X] [Fintype T] [Fintype K]
  [Fintype Y] [DecidableEq K] [DecidableEq Y]

theorem generatorInfo_eq_on_active_rows (w : T → ℝ) (Q R : T → X → ℝ)
    (h : ∀ t, w t ≠ 0 → Q t = R t) : generatorInfo w Q = generatorInfo w R := by
  have hm : mixture w Q = mixture w R := by
    funext x
    unfold mixture
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : w t = 0
    · simp [ht]
    · rw [h t ht]
  have he : (∑ t,w t * entropy (Q t)) = ∑ t,w t * entropy (R t) := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : w t = 0
    · simp [ht]
    · rw [h t ht]
  simp only [generatorInfo,hm,he]

/-- Conditional rows of zero-weight latent atoms can remain zero, as in the
literal Bayes update, without changing either part of the component split. -/
theorem active_generator_component_split (x₀ : X) (cx : X → K) (ct : T → K)
    (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hQ0 : ∀ t x, 0 ≤ Q t x)
    (hQ1 : ∀ t, w t ≠ 0 → ∑ x, Q t x = 1)
    (hs : ∀ t x, w t * Q t x ≠ 0 → cx x = ct t) :
    generatorInfo w Q = entropy (sliceMass ct w) +
      ∑ k, sliceMass ct w k * generatorInfo (conditionalMass ct w k) Q := by
  classical
  let R : T → X → ℝ := fun t x => if w t=0 then (if x=x₀ then 1 else 0) else Q t x
  have hactive (t : T) (ht : w t ≠ 0) : Q t = R t := by
    funext x
    simp [R,ht]
  have hR0 (t : T) (x : X) : 0 ≤ R t x := by
    by_cases ht : w t=0 <;> by_cases hx : x=x₀ <;> simp [R,ht,hx,hQ0]
  have hR1 (t : T) : ∑ x,R t x = 1 := by
    by_cases ht : w t=0
    · simp [R,ht]
    · rw [← hactive t ht]
      exact hQ1 t ht
  have hRs (t : T) (x : X) (hne : w t * R t x ≠ 0) : cx x = ct t := by
    have ht : w t ≠ 0 := fun hz => hne (by simp [hz])
    apply hs t x
    simpa only [hactive t ht] using hne
  have hf := fixed_generator_component_split cx ct w R hw hR0 hR1 hRs
  rw [generatorInfo_eq_on_active_rows w Q R hactive,hf]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  symm
  apply generatorInfo_eq_on_active_rows
  intro t ht
  exact hactive t (fun hz => ht (by simp [conditionalMass,hz]))

theorem literal_history_component_split (x₀ : X) (cx : X → K) (ct : T → K)
    (history : X → Y) (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t x, 0 ≤ Q t x)
    (hs : ∀ t x, w t * Q t x ≠ 0 → cx x = ct t) (h : Y) :
    let W := childWeight history w Q h
    let P := childRow history Q h
    generatorInfo W P = entropy (sliceMass ct W) +
      ∑ k, sliceMass ct W k * generatorInfo (conditionalMass ct W k) P := by
  apply active_generator_component_split x₀ cx ct
  · exact child_weight_nonnegative history w Q hw hQ h
  · exact child_row_nonnegative history Q hQ h
  · intro t ht
    apply conditional_total
    intro hz
    exact ht (by simp [childWeight,hz])
  · exact child_common_support history w Q cx ct hs h

end
end Nightfall.GEv6
