import GSPLinearClauseCompletion

namespace Nightfall.GSP.Arithmetic
open scoped BigOperators

/-- Field gates used for a single plant update. Constants and wiring are
free. There is no microscopic-state or abstract function gate. -/
inductive Circuit (K D : Type)
  | const (b : K)
  | input (i : D)
  | add (c d : Circuit K D)
  | mul (c d : Circuit K D)

def eval {K D : Type} [Field K] (x : D → K) : Circuit K D → K
  | .const b => b
  | .input i => x i
  | .add c d => eval x c + eval x d
  | .mul c d => eval x c * eval x d

def operationCount {K D : Type} : Circuit K D → ℕ
  | .const _ | .input _ => 0
  | .add c d | .mul c d => operationCount c + operationCount d + 1

theorem affine_row {K D : Type} [Field K] (a : D → K) (b : K) (s : Finset D) :
    ∃ c : Circuit K D, operationCount c = 2 * s.card ∧
      ∀ x : D → K, eval x c = b + ∑ j ∈ s, a j * x j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.const b, rfl, fun x => by simp [eval]⟩
  | @insert j s hj ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨.add c (.mul (.const (a j)) (.input j)), ?_, ?_⟩
    · simp only [operationCount, hc, Finset.card_insert_of_notMem hj]
      omega
    · intro x
      simp only [eval, he, Finset.sum_insert hj]
      ring

/-- A dense reduced block-affine update has a circuit at the manuscript's
field-operation scale. Inputs and outputs both use the reduced widths,
including zero-width registers. Communication is not a field gate. -/
def BlockAffineBound : Prop :=
  ∀ (K I : Type) [Field K] [Fintype I] (p : I → ℕ),
    let D := (i : I) × Fin (p i)
    ∀ (a : D → D → K) (b : D → K),
      ∃ c : D → Circuit K D,
        (∀ x i, eval x (c i) = b i + ∑ j, a i j * x j) ∧
        (∑ i, operationCount (c i)) ≤
          2 * ((∑ i, ∑ j, p i * p j) + ∑ i, p i)

theorem block_affine_bound : BlockAffineBound := by
  intro K I _ _ p
  dsimp
  intro a b
  classical
  let D := (i : I) × Fin (p i)
  have rows (i : D) := affine_row (a i) (b i) (Finset.univ : Finset D)
  choose c hc he using rows
  refine ⟨c, (fun x i => he i x), ?_⟩
  simp only [hc, Finset.card_univ, Finset.sum_const, nsmul_eq_mul]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  let n := ∑ i, p i
  change n * (2 * n) ≤ 2 * (n * n + n)
  rw [show n * (2 * n) = 2 * (n * n) by ring]
  exact Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)

end Nightfall.GSP.Arithmetic
