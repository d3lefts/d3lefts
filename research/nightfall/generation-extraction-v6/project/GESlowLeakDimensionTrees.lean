import GESlowLeakObservationCost

namespace Nightfall.GEv6
open Finset Classical
noncomputable section

/-- Every deterministic depth-bounded Boolean-output tree is encoded by
a full fixed-depth tree. Early leaves are padded with unused reads. -/
def PackedDimensionTree (I A : Type) : ℕ → Type
  | 0 => Bool
  | k+1 => I × (A → PackedDimensionTree I A k)

noncomputable instance packedDimensionTreeFintype (I A : Type) [Fintype I] [Fintype A] :
    (k : ℕ) → Fintype (PackedDimensionTree I A k)
  | 0 => inferInstanceAs (Fintype Bool)
  | k+1 =>
    letI := packedDimensionTreeFintype I A k
    inferInstanceAs (Fintype (I × (A → PackedDimensionTree I A k)))

theorem packed_dimension_tree_card {I A : Type} [Fintype I] [Fintype A]
    (hn : 1 ≤ Fintype.card I) (ha : 2 ≤ Fintype.card A) (k : ℕ) :
    Fintype.card (PackedDimensionTree I A k) ≤ (2*Fintype.card I)^(Fintype.card A^k) := by
  let N := Fintype.card I
  let a := Fintype.card A
  have hstep (j : ℕ) :
      Fintype.card (PackedDimensionTree I A (j+1)) =
        N * Fintype.card (PackedDimensionTree I A j)^a := by
    change Fintype.card (I × (A → PackedDimensionTree I A j)) = _
    rw [Fintype.card_prod,Fintype.card_fun]
  have h : ∀ j, Fintype.card (PackedDimensionTree I A j)*N ≤ (2*N)^(a^j) := by
    intro j
    induction j with
    | zero => change Fintype.card Bool*N ≤ (2*N)^(a^0); simp
    | succ j ih =>
      rw [hstep]
      let P := Fintype.card (PackedDimensionTree I A j)
      change N*P^a*N ≤ (2*N)^(a^(j+1))
      calc
        _ = P^a*N^2 := by ring
        _ ≤ P^a*N^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ha)
        _ = (P*N)^a := (mul_pow _ _ _).symm
        _ ≤ ((2*N)^(a^j))^a := Nat.pow_le_pow_left ih _
        _ = _ := by rw [← pow_mul,pow_succ]
  exact (Nat.le_mul_of_pos_right _ (by omega)).trans (h k)

def packedDimensionEval {I A X : Type} (obs : I → X → A) (x : X) :
    (k : ℕ) → PackedDimensionTree I A k → Bool
  | 0, b => b
  | k+1, t => packedDimensionEval obs x k (t.2 (obs t.1 x))

def packedDimensionConst {I A : Type} (i0 : I) (b : Bool) :
    (k : ℕ) → PackedDimensionTree I A k
  | 0 => b
  | k+1 => (i0,fun _ => packedDimensionConst i0 b k)

theorem packed_dimension_const_eval {I A X : Type} (obs : I → X → A) (x : X)
    (i0 : I) (b : Bool) (k : ℕ) :
    packedDimensionEval obs x k (packedDimensionConst i0 b k) = b := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem packed_dimension_round_tree {I A X : Type} (obs : I → X → A) (i0 : I)
    (r : ReadTree I A) :
    ∀ k, Fits k r → ∃ t : PackedDimensionTree I A k, ∀ x,
      packedDimensionEval obs x k t = decide ((1/2:ℝ) ≤ evalRead obs x r) := by
  induction r with
  | stop z =>
    intro k _
    exact ⟨packedDimensionConst i0 (decide ((1/2:ℝ)≤z)) k,fun x =>
      packed_dimension_const_eval obs x i0 _ k⟩
  | read i next ih =>
    intro k hr
    cases k with
    | zero => exact False.elim hr
    | succ k =>
      choose t ht using fun a => ih a k (hr a)
      exact ⟨(i,t),fun x => ht (obs i x) x⟩

end
end Nightfall.GEv6
