import GEExtraction
import GEQuantumSliceOptimum

namespace Nightfall.GEv6.TaskPricing
open Finset
noncomputable section
variable {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq X]

def eventPart {T : Type*} (c : T → Bool) (a : Bool) (P : T → ℝ) (t : T) : ℝ :=
  if c t = a then P t else 0

def eventMass {T : Type*} [Fintype T] (c : T → Bool) (a : Bool) (P : T → ℝ) : ℝ :=
  ∑ t, eventPart c a P t

def bernoulliKLSplit (x y u v : ℝ) : ℝ :=
  x * (Real.log x - Real.log u) + y * (Real.log y - Real.log v)

def binaryKL (x u : ℝ) : ℝ := bernoulliKLSplit x (1-x) u (1-u)

theorem event_masses_add {T : Type*} [Fintype T] (c : T → Bool) (P : T → ℝ) :
    eventMass c true P + eventMass c false P = ∑ t, P t := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  cases h : c t <;> simp [eventPart,h]

/-- Data processing of relative entropy for the actual binary event,
including zero-probability atoms through the required absolute continuity. -/
theorem binary_event_kl_le {T : Type*} [Fintype T]
    (c : T → Bool) (P Q : T → ℝ) (hP : ∀ t, 0 ≤ P t) (hQ : ∀ t, 0 ≤ Q t)
    (hPQ : ∀ t, Q t = 0 → P t = 0) (htP : ∑ t, P t = 1) (htQ : ∑ t, Q t = 1) :
    binaryKL (eventMass c true P) (eventMass c true Q) ≤
      Nightfall.GEv6.Extraction.klDiv P Q := by
  have hlog (a : Bool) :=
    Nightfall.GEv6.Extraction.log_sum_le (eventPart c a P) (eventPart c a Q)
      (fun t => by unfold eventPart; split <;> simp_all)
      (fun t => by unfold eventPart; split <;> simp_all)
      (fun t ht => by
        by_cases h : c t = a
        · simp [eventPart,h] at ht ⊢
          exact hPQ t ht
        · simp [eventPart,h])
  have h := add_le_add (hlog true) (hlog false)
  have hP' : eventMass c false P = 1 - eventMass c true P := by
    linarith [event_masses_add c P, htP]
  have hQ' : eventMass c false Q = 1 - eventMass c true Q := by
    linarith [event_masses_add c Q, htQ]
  change _ + _ ≤ _ at h
  have hs : (∑ t, eventPart c true P t *
      (Real.log (eventPart c true P t) - Real.log (eventPart c true Q t))) +
      (∑ t, eventPart c false P t *
      (Real.log (eventPart c false P t) - Real.log (eventPart c false Q t))) =
      Nightfall.GEv6.Extraction.klDiv P Q := by
    unfold Nightfall.GEv6.Extraction.klDiv
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    cases e : c t <;> simp [eventPart,e]
  rw [hs] at h
  change bernoulliKLSplit (eventMass c true P) (eventMass c false P)
    (eventMass c true Q) (eventMass c false Q) ≤ _ at h
  rw [hP',hQ'] at h
  exact h

theorem pad_task_slices (S : Z → Finset X) (m : ℕ)
    (hm : ∀ z, (S z).card ≤ m) (hmX : m ≤ Fintype.card X) :
    ∃ T : Z → Finset X, (∀ z, S z ⊆ T z) ∧ ∀ z, (T z).card = m := by
  classical
  have h (z : Z) : ∃ U : Finset X, S z ⊆ U ∧ U.card = m := by
    obtain ⟨U,hSU,_,hU⟩ := Finset.exists_subsuperset_card_eq (subset_univ (S z))
      (hm z) (by simpa using hmX)
    exact ⟨U,hSU,hU⟩
  choose T hST hT using h
  exact ⟨T,hST,hT⟩

end
end Nightfall.GEv6.TaskPricing
