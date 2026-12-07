import GESlowLeakCore

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {X T I A : Type} [Fintype X] [Fintype T] [Fintype A]
  [DecidableEq A]

/-- A per-read cap on genuinely reachable histories. Stopped paths and
outcomes of zero probability impose no obligations. -/
def reachableReadLeak (obs : I → X → A) (ρ : ℝ) :
    (T → ℝ) → (T → X → ℝ) → ReadTree I A → Prop
  | _, _, .stop _ => True
  | w, Q, .read i next =>
    generatorInfo w (observationRows (obs i) Q) ≤ ρ ∧
    ∀ a, 0 < sliceMass (obs i) (mixture w Q) a →
      reachableReadLeak obs ρ (childWeight (obs i) w Q a) (childRow (obs i) Q a) (next a)

theorem gainAtDepth_le_reachable_read_leak (obs : I → X → A) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∀ (r : ReadTree I A) (k : ℕ) (w : T → ℝ) (Q : T → X → ℝ),
      (∀ t, 0 ≤ w t) → (∑ t, w t = 1) →
      (∀ t x, 0 ≤ Q t x) → (∀ t, w t ≠ 0 → ∑ x, Q t x = 1) →
      reachableReadLeak obs ρ w Q r → gainAtDepth obs k w Q r ≤ ρ := by
  intro r
  induction r with
  | stop v =>
    intro k w Q _ _ _ _ _
    cases k <;> exact hρ
  | read i next ih =>
    intro k w Q hw0 hw1 hQ0 hQ1 hcap
    rcases hcap with ⟨hhere,hnext⟩
    cases k with
    | zero => exact hhere
    | succ k =>
      have hm : ∑ x, mixture w Q x = 1 := by
        unfold mixture
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        calc
          _ = ∑ t, w t := by
            apply Finset.sum_congr rfl
            intro t _
            by_cases ht : w t = 0
            · simp [ht]
            · simp [hQ1 t ht]
          _ = 1 := hw1
      have htotal : ∑ a, sliceMass (obs i) (mixture w Q) a = 1 := by
        unfold sliceMass
        rw [Finset.sum_comm]
        simpa using hm
      change (∑ a, sliceMass (obs i) (mixture w Q) a *
        gainAtDepth obs k (childWeight (obs i) w Q a) (childRow (obs i) Q a) (next a)) ≤ ρ
      calc
        _ ≤ ∑ a, sliceMass (obs i) (mixture w Q) a * ρ := by
          apply Finset.sum_le_sum
          intro a _
          have ha0 : 0 ≤ sliceMass (obs i) (mixture w Q) a :=
            slice_nonneg (obs i) _ (fun x => Finset.sum_nonneg fun t _ =>
              mul_nonneg (hw0 t) (hQ0 t x)) a
          by_cases hzero : sliceMass (obs i) (mixture w Q) a = 0
          · simp [hzero]
          · have ha := lt_of_le_of_ne ha0 (Ne.symm hzero)
            apply mul_le_mul_of_nonneg_left _ ha0
            apply ih a k _ _
            · exact child_weight_nonnegative (obs i) w Q hw0 hQ0 a
            · exact child_weight_total (obs i) w Q a hzero
            · exact child_row_nonnegative (obs i) Q hQ0 a
            · intro t ht
              apply conditional_total
              intro hrow
              exact ht (by simp [childWeight,hrow])
            · exact hnext a ha
        _ = ρ := by rw [← Finset.sum_mul,htotal,one_mul]

theorem actual_reachable_slow_leak_lower [DecidableEq I]
    (obs : I → X → A) (r : ReadTree I A) (n : ℕ)
    (w : T → ℝ) (Q : T → X → ℝ)
    (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hQ0 : ∀ t x, 0 ≤ Q t x) (hQ1 : ∀ t, ∑ x, Q t x = 1) (hfit : Fits n r)
    (u : T → ℝ) (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1)
    (est : ↥(possibleReadTranscripts r) → ℝ) (ρ γ : ℝ)
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hcap : reachableReadLeak obs ρ w Q r)
    (hmse : (∑ t, ∑ x, w t * Q t x * (u t - est (treeTranscript obs r x)) ^ 2) ≤
      (∑ t, w t * u t ^ 2 - (∑ t, w t * u t) ^ 2) - γ) :
    0 < ρ ∧ 2 * γ / ρ ≤ (n : ℝ) :=
  slow_leak_actual_tree_lower obs r n w Q hw0 hw1 hQ0 hQ1 hfit u hu0 hu1 est ρ γ hρ hγ
    (fun k _ => gainAtDepth_le_reachable_read_leak obs ρ hρ r k w Q hw0 hw1 hQ0
      (fun t _ => hQ1 t) hcap) hmse

end
end Nightfall.GEv6
