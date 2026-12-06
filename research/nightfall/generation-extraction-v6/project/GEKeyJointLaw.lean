import GEKeyRate
import GEKeyEventTable

namespace Nightfall.GEv6.FullRank
open Finset Nightfall.GEv6
noncomputable section

variable {K : Type} [Fintype K] [DecidableEq K]

def leftKeyLaw (q : K × K → ℝ) (k : K) : ℝ :=
  ∑ z, if z.1 = k then q z else 0

def keyMismatch (q : K × K → ℝ) : ℝ :=
  ∑ z, if z.1 ≠ z.2 then q z else 0

theorem left_key_law_total (q : K × K → ℝ) :
    ∑ k, leftKeyLaw q k = ∑ z, q z := by
  simp only [leftKeyLaw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro z _
  simp [eq_comm]

theorem left_key_law_nonneg (q : K × K → ℝ) (hq : ∀ z, 0 ≤ q z) (k : K) :
    0 ≤ leftKeyLaw q k := by
  apply Finset.sum_nonneg
  intro z _
  split <;> simp_all

def eventCell (q : K × K → ℝ) (S : Finset K) (a b : Bool) : ℝ :=
  ∑ z, if decide (z.1 ∈ S) = a ∧ decide (z.2 ∈ S) = b then q z else 0

theorem eventCell_nonneg (q : K × K → ℝ) (hq : ∀ z, 0 ≤ q z)
    (S : Finset K) (a b : Bool) : 0 ≤ eventCell q S a b := by
  apply Finset.sum_nonneg
  intro z _
  split <;> simp_all

theorem eventCell_total (q : K × K → ℝ) (S : Finset K) :
    eventCell q S true true + eventCell q S true false +
      eventCell q S false true + eventCell q S false false = ∑ z, q z := by
  simp only [eventCell, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro z _
  by_cases ha : z.1 ∈ S <;> by_cases hb : z.2 ∈ S <;> simp [ha,hb]

def keyEventOfLaw (q : K × K → ℝ) (hq : ∀ z, 0 ≤ q z)
    (ht : ∑ z, q z = 1) (S : Finset K) : KeyEventTable where
  yesYes := eventCell q S true true
  yesNo := eventCell q S true false
  noYes := eventCell q S false true
  noNo := eventCell q S false false
  yesNo_nonneg := eventCell_nonneg q hq S true false
  noYes_nonneg := eventCell_nonneg q hq S false true
  normalized := (eventCell_total q S).trans ht

theorem event_left_eq_sum_key_law (q : K × K → ℝ) (hq : ∀ z, 0 ≤ q z)
    (ht : ∑ z, q z = 1) (S : Finset K) :
    (keyEventOfLaw q hq ht S).left = ∑ k ∈ S, leftKeyLaw q k := by
  change eventCell q S true true + eventCell q S true false = _
  unfold eventCell leftKeyLaw
  rw [← Finset.sum_add_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro z _
  have hs : (∑ k ∈ S, if z.1 = k then q z else 0) = if z.1 ∈ S then q z else 0 := by
    by_cases h : z.1 ∈ S
    · rw [if_pos h, Finset.sum_eq_single_of_mem z.1 h]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro k hk
      have hne : z.1 ≠ k := fun e => h (e.symm ▸ hk)
      simp [hne]
  rw [hs]
  by_cases ha : z.1 ∈ S <;> by_cases hb : z.2 ∈ S <;> simp [ha,hb]

theorem event_mismatch_le_key_mismatch (q : K × K → ℝ) (hq : ∀ z, 0 ≤ q z)
    (ht : ∑ z, q z = 1) (S : Finset K) :
    (keyEventOfLaw q hq ht S).mismatch ≤ keyMismatch q := by
  change eventCell q S true false + eventCell q S false true ≤ _
  unfold eventCell keyMismatch
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases ha : z.1 ∈ S <;> by_cases hb : z.2 ∈ S
  · simpa [ha,hb] using (show 0 ≤ (if z.1 ≠ z.2 then q z else 0) by split <;> simp_all)
  · have hn : z.1 ≠ z.2 := fun h => hb (h ▸ ha)
    simp [ha,hb,hn]
  · have hn : z.1 ≠ z.2 := fun h => ha (h.symm ▸ hb)
    simp [ha,hb,hn]
  · simpa [ha,hb] using (show 0 ≤ (if z.1 ≠ z.2 then q z else 0) by split <;> simp_all)

/-- Positive key rate under a subunit uniform event correlation bound
forces nonzero key disagreement. The hypothesis is the remaining
operational correlation bridge, not an assumed key-law identity. -/
theorem positive_rate_joint_key_mismatch (q : K × K → ℝ)
    (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z = 1)
    (n r b s m : ℝ) (hn : 0 < n) (hr : 0 < r) (hb : 0 < b) (hm : m < 1)
    (hsize : Real.log (Fintype.card K : ℝ) / Real.log 2 ≤ b*n)
    (hrate : n*r - s ≤ entropy (leftKeyLaw q) / Real.log 2)
    (hsmall : s+1 ≤ n*r/2)
    (hc : ∀ S : Finset K,
      let T := keyEventOfLaw q hq ht S
      T.covariance ≤ m * Real.sqrt (T.left*(1-T.left) * (T.right*(1-T.right)))) :
    let γ := min (1/3 : ℝ) (r/(2*b))
    min (γ/2) ((1-m)*γ*(1-γ)) ≤ keyMismatch q := by
  let γ := min (1/3 : ℝ) (r/(2*b))
  have hg : 0 < γ := lt_min (by norm_num) (by positivity)
  have hg3 : γ ≤ 1/3 := min_le_left _ _
  have hp := left_key_law_nonneg q hq
  have hpt : ∑ k, leftKeyLaw q k = 1 := (left_key_law_total q).trans ht
  have hmax (k : K) : leftKeyLaw q k ≤ 1-γ := by
    have hh := positive_key_rate_mass_gap (leftKeyLaw q) hp hpt k n r b s hn hb hsize hrate hsmall
    have hg' : γ ≤ r/(2*b) := min_le_right _ _
    linarith
  obtain ⟨S,hL,hR⟩ := balanced_key_event (leftKeyLaw q) hpt γ hg hg3 hmax
  have he := event_left_eq_sum_key_law q hq ht S
  have h := (keyEventOfLaw q hq ht S).forces_error γ m hg hg3
    (he.symm ▸ hL) (he.symm ▸ hR) hm (hc S)
  exact h.trans (event_mismatch_le_key_mismatch q hq ht S)

end
end Nightfall.GEv6.FullRank
