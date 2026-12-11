import SupportPhaseStatements

namespace BranchMagic

/-- Actual finite smooth protocols on attained histories. Each readout is
a bounded continuous function; selection is continuous in its uniform norm.
On compact X every continuous scalar function has such a representative. -/
inductive FiniteSmooth (X : Type) [TopologicalSpace X] :
    (n : ℕ) → (X → Fin n → ℝ) → Prop where
  | zero (T : X → Fin 0 → ℝ) : FiniteSmooth X 0 T
  | step {n : ℕ} {T : X → Fin n → ℝ}
      (h : FiniteSmooth X n T)
      (sel : Set.range T → BoundedContinuousFunction X ℝ)
      (hc : Continuous sel) :
      FiniteSmooth X (n+1)
        (fun x => Fin.cons (sel ⟨T x, ⟨x,rfl⟩⟩ x) (T x))

/-- Theorem 4.2: at each length, the actual maps realized by unrestricted
smooth protocols are exactly the continuous Euclidean questionnaires. -/
def finiteSmoothExact : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X]
    (n : ℕ) (T : X → Fin n → ℝ),
    FiniteSmooth X n T ↔ Continuous T

def SmoothLossBounds {X Y : Type} [TopologicalSpace X]
    (n : ℕ) (loss : X → Y → ℝ) : Set ℝ :=
  {e | ∃ (T : X → Fin n → ℝ) (decode : (Fin n → ℝ) → Y),
    FiniteSmooth X n T ∧ ∀ x, loss x (decode (T x)) ≤ e}

def FixedLossBounds {X Y : Type} [TopologicalSpace X]
    (n : ℕ) (loss : X → Y → ℝ) : Set ℝ :=
  {e | ∃ (T : X → Fin n → ℝ) (decode : (Fin n → ℝ) → Y),
    Continuous T ∧ ∀ x, loss x (decode (T x)) ≤ e}

/-- Theorem 16.1, arbitrary tasks and arbitrary loss functions:
the feasible uniform loss bounds, and hence their infima, are identical. -/
def smoothTaskLoss : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X]
    (n : ℕ) (loss : X → Y → ℝ),
    SmoothLossBounds n loss = FixedLossBounds n loss ∧
    sInf (SmoothLossBounds n loss) = sInf (FixedLossBounds n loss)

/-- Theorem 16.1, exact task recovery: a real transcript has an arbitrary
decoder of the task iff the task is constant on its fibres.
Nonempty codomain is needed only for unattained histories. -/
def smoothTaskExact : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [Nonempty Y]
    (n : ℕ) (task : X → Y),
    (∃ (T : X → Fin n → ℝ) (decode : (Fin n → ℝ) → Y),
      FiniteSmooth X n T ∧ ∀ x, decode (T x) = task x) ↔
    (∃ T : X → Fin n → ℝ, Continuous T ∧
      ∀ x z, T x = T z → task x = task z)

/-- For any fixed continuous transcript, the set of feasible losses is
characterized exactly by the existence of a common approximate centre
on each attained fibre. This does not assume that Chebyshev centres exist. -/
def fibreLossBounds : Prop :=
  ∀ (X Y : Type) [Nonempty Y] (n : ℕ)
    (T : X → Fin n → ℝ) (loss : X → Y → ℝ) (e : ℝ),
    (∃ decode : (Fin n → ℝ) → Y, ∀ x, loss x (decode (T x)) ≤ e) ↔
    (∀ h ∈ Set.range T, ∃ z : Y, ∀ x, T x = h → loss x z ≤ e)

/-- The algebraic Parseval merging identity in Lemma 17.1. -/
def signedMerge : Prop :=
  ∀ a b : ℂ,
    (Complex.normSq (a+b) + Complex.normSq (a-b)) / 2 =
      Complex.normSq a + Complex.normSq b

end BranchMagic
