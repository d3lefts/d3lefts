import CoreStatements

namespace BranchMagic

/-- Smooth protocols use only attained histories; on a compact domain bounded
continuous functions are isometrically equivalent to continuous functions
with the supremum norm. Newest-first Fin histories are used. -/
def SmoothLaw (X : Type) [TopologicalSpace X]
    (T : (n : ℕ) → X → Fin n → ℝ)
    (select : (n : ℕ) → Set.range (T n) → BoundedContinuousFunction X ℝ) : Prop :=
  (∀ n, Continuous (select n)) ∧
  (∀ n x, T (n + 1) x =
    Fin.cons ((select n ⟨T n x, ⟨x, rfl⟩⟩) x) (T n x))

/-- Lemma 4.1: continuity of the entire history, not just each readout. -/
def smoothTranscript : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X]
    (T : (n : ℕ) → X → Fin n → ℝ)
    (select : (n : ℕ) → Set.range (T n) → BoundedContinuousFunction X ℝ),
    SmoothLaw X T select → ∀ n, Continuous (T n)

/-- Transcript-equivalence core of Theorems 4.2 and 16.1: all smooth policies
are simulated by fixed questionnaires, with exactly the same transcript.
Thus every task and decoder has identical outcomes pointwise. -/
def smoothQuestionnaire : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X]
    (T : (n : ℕ) → X → Fin n → ℝ)
    (select : (n : ℕ) → Set.range (T n) → BoundedContinuousFunction X ℝ),
    SmoothLaw X T select → ∀ n,
    ∃ g : Fin n → C(X, ℝ), ∀ x : X, (fun i => g i x) = T n x

/-- Multiplicative second difference of a group-valued phase. -/
def phaseRect {V G : Type} [Add V] [CommGroup G] (ζ : V → G)
    (x g v : V) : G :=
  ζ x * (ζ (x + g))⁻¹ * (ζ (x + v))⁻¹ * ζ (x + g + v)

/-- Theorem 11.3(b), for any commutative phase group and exponent-two
additive group. In the manuscript G is the unit circle and c = -1.
The three directions have common sum w, and v3 = v1 + v2. -/
def threeRectangles : Prop :=
  ∀ (V G : Type) [AddCommGroup V] [CommGroup G],
    (∀ x : V, x + x = 0) →
    ∀ (ζ : V → G) (c : G) (w v1 v2 : V),
    c ≠ 1 →
    (∀ x, phaseRect ζ x (w + v1) v1 = c) →
    (∀ x, phaseRect ζ x (w + v2) v2 = c) →
    (∀ x, phaseRect ζ x (w + (v1 + v2)) (v1 + v2) = c) →
    False

/-- Seed generator rows of Theorem 13.1, leftmost printed coordinate is bit 0. -/
def seedWord (x : ℕ) : ℕ :=
  Nat.xor (if x.testBit 0 then 2387456 else 0)
  (Nat.xor (if x.testBit 1 then 3241500 else 0)
  (Nat.xor (if x.testBit 2 then 3521569 else 0)
  (Nat.xor (if x.testBit 3 then 4179974 else 0)
  (Nat.xor (if x.testBit 4 then 3796998 else 0)
  (Nat.xor (if x.testBit 5 then 4063288 else 0)
    (if x.testBit 6 then 4194240 else 0))))))

def seedWeight (x : ℕ) : ℕ :=
  ((List.range 22).filter (fun j => (seedWord x).testBit j)).length

def seedDistance : Prop :=
  (∀ x : Fin 128, x.val ≠ 0 → 5 ≤ seedWeight x.val) ∧
  seedWeight 24 = 5

def seedLightCross : Prop :=
  (∀ x : Fin 128, x.val.testBit 6 = true →
    (seedWeight x.val ≤ 9 ↔ ∃ i : Fin 7, x.val = (seedPairs i).1)) ∧
  (∀ i : Fin 7, seedWeight (seedPairs i).1 = 9)

def seedForcedKernels : Prop :=
  ∀ i : Fin 7, ∀ x : Fin 128,
    ((seedWord (seedPairs i).1 &&& seedWord x.val) = 0 ↔
      x.val = 0 ∨ x.val = (seedPairs i).2)

def seedMoment (j k : ℕ) : ℕ :=
  ((List.ofFn (fun i : Fin 7 =>
    (seedPairs i).1.testBit j && (seedPairs i).2.testBit k)).filter id).length % 2

def seedAlternating : Prop :=
  (∀ j k : Fin 7, seedMoment j.val k.val = seedMoment k.val j.val) ∧
  (∀ j : Fin 7, seedMoment j.val j.val = 0)

def seedCosetCoordinate : Prop :=
  ∀ x : Fin 128, (seedWord x.val).testBit 6 = x.val.testBit 6

end BranchMagic
