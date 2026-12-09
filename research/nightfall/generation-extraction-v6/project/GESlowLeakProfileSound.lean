import GESlowLeakRuleBindings

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {I A T : Type} [Fintype I] [Fintype A] [Fintype T] [DecidableEq I] [DecidableEq A]

/-- Cut a tree just before its next paid read at depth n. -/
def paidPrefix : ℕ → ReadTree I A → ReadTree I A
  | 0, _ => .stop 0
  | _+1, .stop z => .stop z
  | n+1, .read i next => .read i (fun a => paidPrefix n (next a))

theorem paidPrefix_fits (n : ℕ) (r : ReadTree I A) : Fits n (paidPrefix n r) := by
  induction n generalizing r with
  | zero => trivial
  | succ n ih =>
    cases r with
    | stop => trivial
    | read i next => exact fun a => ih (next a)

/-- Prefix truncation leaves the expected gain of the included read
unchanged, even when some branches stop before that read. -/
theorem paidPrefix_same_gain (obs : I → (I → A) → A) (k : ℕ)
    (w : T → ℝ) (Q : T → (I → A) → ℝ) (r : ReadTree I A) :
    gainAtDepth obs k w Q (paidPrefix (k+1) r) = gainAtDepth obs k w Q r := by
  induction k generalizing w Q r with
  | zero => cases r <;> rfl
  | succ k ih =>
    cases r with
    | stop => rfl
    | read i next =>
      simp only [paidPrefix,gainAtDepth]
      apply Finset.sum_congr rfl
      intro a _
      rw [ih]

theorem canonical_profile_controls_paid_read
    (w : T → ℝ) (Q : T → (I → A) → ℝ)
    (hw0 : ∀ t,0 ≤ w t) (hw1 : ∑ t,w t=1)
    (hQ0 : ∀ t x,0 ≤ Q t x) (hQ1 : ∀ t,∑ x,Q t x=1)
    (r : ReadTree I A) (k : ℕ) :
    gainAtDepth (fun i (x : I → A) => x i) k w Q r ≤ fixedAssignmentLeakMax (k+1) w Q := by
  let obs : I → (I → A) → A := fun i x => x i
  let ρ := fixedAssignmentLeakMax (k+1) w Q
  have hρ : 0 ≤ ρ := fixedAssignmentLeakMax_nonnegative _ _ _
  have hcap : reachableReadLeak obs ρ w Q (paidPrefix (k+1) r) := by
    apply canonical_fixed_cylinder_cap_reaches_tree obs (k+1) w Q hρ hw1 hQ0
      (fun t _ => hQ1 t) ?_ (paidPrefix (k+1) r) (paidPrefix_fits (k+1) r)
    intro F i hF hnew hmass
    exact fixedAssignmentReadInfo_le_max (k+1) w Q F i hF hnew hmass
  rw [← paidPrefix_same_gain obs k w Q r]
  exact gainAtDepth_le_reachable_read_leak obs ρ hρ _ k w Q hw0 hw1 hQ0
    (fun t _ => hQ1 t) hcap

/-- The literal Lemma I rate witness gives a valid lower bound for the
actual tree. This uses a separate canonical leakage cap for every depth. -/
theorem canonical_information_witness_sound
    (w : T → ℝ) (Q : T → (I → A) → ℝ)
    (hw0 : ∀ t,0 ≤ w t) (hw1 : ∑ t,w t=1)
    (hQ0 : ∀ t x,0 ≤ Q t x) (hQ1 : ∀ t,∑ x,Q t x=1)
    (r : ReadTree I A) (n : ℕ) (hfit : Fits n r)
    (u : T → ℝ) (hu0 : ∀ t,0 ≤ u t) (hu1 : ∀ t,u t≤1)
    (est : ↥(possibleReadTranscripts r) → ℝ) (γ : ℝ) (k : ℕ)
    (hmse : (∑ t,∑ x,w t*Q t x*
       (u t-est (treeTranscript (fun i (x : I → A) => x i) r x))^2) ≤
       (∑ t,w t*u t^2-(∑ t,w t*u t)^2)-γ)
    (hK : actualInformationWitness w Q γ k) : k ≤ n := by
  let obs : I → (I → A) → A := fun i x => x i
  have hl := Extraction.extraction_requirement (treeTranscript obs r) w Q
    hw0 hw1 hQ0 hQ1 u hu0 hu1 est
  change _ - terminalTranscriptInfo obs r w Q / 2 ≤ _ at hl
  have hi : 2*γ ≤ terminalTranscriptInfo obs r w Q := by linarith
  rw [exact_literal_paid_read_ledger obs r n w Q hw0 hw1 hQ0 hQ1 hfit] at hi
  have hsum : (∑ j ∈ range n, gainAtDepth obs j w Q r) ≤
      ∑ j ∈ range n, fixedAssignmentLeakMax (j+1) w Q :=
    Finset.sum_le_sum fun j _ => canonical_profile_controls_paid_read w Q hw0 hw1 hQ0 hQ1 r j
  by_contra! h
  exact (not_lt_of_ge (hi.trans hsum)) (hK n h)

end
end Nightfall.GEv6
