import VolumeII.Certificates

/-! Deadline statements for the fixed experiment. The four finite exclusions
are explicit premises of the transfer theorem. The pressure on the first
two observation rows and the count identity require no computational premises. -/
namespace VolumeII.FixedCount
open Finset Parity Deadline Arrival Packed

def doubles (w : Plan) : Mask := univ.filter fun i => (w i).card = 2
def excess (w : Plan) : ℕ := ∑ i : Label, ((w i).card - 3)
def succeeds (w : Plan) (n : ℕ) : Prop :=
  ∀ s : Mask, 4 ≤ s.card → lossless (mask w s) n

/-- Local tests on a set of two-call switches. Off-set dates may even
depend on the four-switch test. The interior masks use one common plan. -/
def Excluded (n k : ℕ) : Prop :=
  ∀ (w : Plan) (a : Mask), a.card = k → a ⊆ doubles w → legalPlan n w →
    (∀ s : Mask, s ⊆ a → 4 ≤ s.card → lossless (mask w s) n) →
    (∀ s : Mask, s.card = 4 → ∃ v : Plan, legalPlan n v ∧
      (∀ i ∈ a, v i = w i) ∧ lossless (mask v s) n) → False

def countGoal : Prop := ∀ (w : Plan) (n : ℕ), succeeds w n →
  paid w + (doubles w).card = 24 + excess w ∧
  (6 ≤ (doubles w).card → 235 ≤ n) ∧
  (8 ≤ (doubles w).card → 236 ≤ n) ∧
  252 + excess w ≤ paid w + n

def transferGoal : Prop :=
  Excluded 234 5 → Excluded 235 6 → Excluded 236 7 → Excluded 237 8 →
  ∀ (w : Plan) (n : ℕ), legalPlan n w → succeeds w n →
    230 + (doubles w).card ≤ n ∧ 254 + excess w ≤ paid w + n ∧
    (paid w + n ≤ 254 → ∀ i, (w i).card = 2 ∨ (w i).card = 3)

end VolumeII.FixedCount
