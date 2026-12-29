import VolumeII.Inspection

/-! A deterministic inspector may use previous replies to choose the next
item. A policy gives an order for every reply vector. Only the prefix up to
the first positive reply is observed. The unused suffix may be filled in
arbitrarily subject to causality and nonrepetition. -/
noncomputable section
namespace VolumeII.Inspection
open Finset

abbrev Policy (n : ℕ) := (Fin n → Bool) → Rank n

def Causal (n : ℕ) (p : Policy n) : Prop :=
  ∀ (a b : Fin n → Bool) (i : Fin n), (∀ j : Fin n, j < i → a j = b j) →
    (p a).symm i = (p b).symm i

def FirstAt (n : ℕ) (r : Rank n) (B : Finset (Fin n)) (t : Fin n) : Prop :=
  r.symm t ∉ B ∧ ∀ j : Fin n, j < t → r.symm j ∈ B

def Transcript (n : ℕ) (p : Policy n) (B : Finset (Fin n))
    (a : Fin n → Bool) (t : Fin n) : Prop :=
  (∀ j : Fin n, j < t → a j = false) ∧ a t = true ∧ FirstAt n (p a) B t

def queryCount (n : ℕ) (t : Fin n) : ℝ :=
  1 + ((univ.filter fun i : Fin n => i < t).card : ℝ)

theorem negative_path (n : ℕ) (p : Policy n) (hp : Causal n p)
    (B : Finset (Fin n)) (a : Fin n → Bool) (t : Fin n)
    (prior : ∀ j : Fin n, j < t → a j = false) :
    FirstAt n (p a) B t ↔ FirstAt n (p (fun _ => false)) B t := by
  have same (i : Fin n) (hi : i ≤ t) :
      (p a).symm i = (p (fun _ => false)).symm i :=
    hp a (fun _ => false) i (fun j hj => prior j (lt_of_lt_of_le hj hi))
  unfold FirstAt
  rw [same t le_rfl]
  constructor
  · rintro ⟨good, bad⟩
    refine ⟨good, ?_⟩
    intro j hj
    rw [← same j hj.le]
    exact bad j hj
  · rintro ⟨good, bad⟩
    refine ⟨good, ?_⟩
    intro j hj
    rw [same j hj.le]
    exact bad j hj

theorem order_path (n : ℕ) (r : Rank n) (B : Finset (Fin n)) (hb : B.card < n) :
    ∃ t : Fin n, FirstAt n r B t ∧ checks n r B = queryCount n t := by
  obtain ⟨y, hy, before, cost⟩ := receipt n r B hb
  refine ⟨r y, ⟨by simpa using hy, ?_⟩, ?_⟩
  · intro j hj
    apply before
    simpa using hj
  · have count : (univ.filter fun x => r x < r y).card =
        (univ.filter fun i : Fin n => i < r y).card := by
      refine card_bij (fun x _ => r x) ?_ ?_ ?_
      · intro x h
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
      · exact fun x _ z _ e => r.injective e
      · intro j h
        obtain ⟨x, rfl⟩ := r.surjective j
        exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩, rfl⟩
    unfold queryCount
    rw [cost, count]

/-- There is a realizable first positive prefix, and every such prefix
costs exactly as much as the fixed all-negative order. -/
theorem adaptive_path (n : ℕ) (p : Policy n) (hp : Causal n p)
    (B : Finset (Fin n)) (hb : B.card < n) :
    (∃ (a : Fin n → Bool) (t : Fin n), Transcript n p B a t) ∧
    ∀ (a : Fin n → Bool) (t : Fin n), Transcript n p B a t →
      checks n (p (fun _ => false)) B = queryCount n t := by
  obtain ⟨i, firstHit, cost⟩ := order_path n (p (fun _ => false)) B hb
  constructor
  · let a : Fin n → Bool := fun j => decide (j = i)
    have prior (j : Fin n) (hj : j < i) : a j = false := by simp [a, hj.ne]
    exact ⟨a, i, prior, by simp [a], (negative_path n p hp B a i prior).mpr firstHit⟩
  · rintro a t ⟨prior, _, hit⟩
    have same := (negative_path n p hp B a t prior).mp hit
    rcases lt_trichotomy i t with h | h | h
    · exact (firstHit.1 (same.2 i h)).elim
    · rw [← h]
      exact cost
    · exact (same.1 (firstHit.2 t h)).elim

/-- The single adverse k-set is chosen independently of the private seed.
The previous theorem also gives existence of a transcript for each seed. -/
theorem adaptive_lower (n k : ℕ) (hk : k < n) (U : Type) [Fintype U]
    (p : U → Policy n) (hp : ∀ u : U, Causal n (p u))
    (q : U → ℝ) (mass : ∑ u, q u = 1) :
    ∃ B : Finset (Fin n), B.card = k ∧
      ∀ (a : U → Fin n → Bool) (t : U → Fin n),
        (∀ u : U, Transcript n (p u) B (a u) (t u)) →
          value n k ≤ ∑ u, q u * queryCount n (t u) := by
  obtain ⟨D, _, hd⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (show k ≤ (univ : Finset (Fin n)).card by simpa using hk.le)
  let r : U → Rank n := fun u => p u (fun _ => false)
  have equal (u : U) :
      (∑ s : Rank n, checks n (r u) (D.map s.toEmbedding)) =
        (Fintype.card (Rank n) : ℝ) * value n k := by
    calc
      _ = ∑ v : Rank n, checks n v D :=
        Fintype.sum_equiv (post n (r u)) _ _ (fun s => relabel n D (r u) s)
      _ = _ := by rw [total_checks, hd]
  obtain ⟨s, h⟩ := Randomization.minimax_lower
    (fun (u : U) (s : Rank n) => checks n (r u) (D.map s.toEmbedding)) q mass (value n k) equal
  let B := D.map s.toEmbedding
  have hb : B.card = k := by unfold B; rw [card_map, hd]
  refine ⟨B, hb, ?_⟩
  intro a t run
  have cost (u : U) : checks n (r u) B = queryCount n (t u) :=
    (adaptive_path n (p u) (hp u) B (by rw [hb]; exact hk)).2 (a u) (t u) (run u)
  change value n k ≤ ∑ u, q u * checks n (r u) B at h
  simp_rw [cost] at h
  exact h

end VolumeII.Inspection
