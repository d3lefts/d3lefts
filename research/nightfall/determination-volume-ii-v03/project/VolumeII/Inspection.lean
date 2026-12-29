import VolumeII.Randomization
import Mathlib.Data.Fintype.Perm

/-! Page 31. An order gives the position of every item. Each bad item
adds one check exactly if it precedes every good item. The final positive
receipt costs one more check. The update is fixed before randomization. -/
noncomputable section
namespace VolumeII.Inspection
open Finset

abbrev Rank (n : ℕ) := Equiv.Perm (Fin n)

def first (n : ℕ) (r : Rank n) (S : Finset (Fin n)) (x : Fin n) : ℝ :=
  if ∀ y ∈ S, r x ≤ r y then 1 else 0

def checks (n : ℕ) (r : Rank n) (B : Finset (Fin n)) : ℝ :=
  1 + ∑ x ∈ B, first n r (insert x Bᶜ) x

def value (n k : ℕ) : ℝ := ((n : ℝ) + 1) / ((n : ℝ) - k + 1)

def uniform (n : ℕ) (_ : Rank n) : ℝ := 1 / (Fintype.card (Rank n) : ℝ)

/-- The first good item is checked, and every item before it is bad. -/
theorem receipt (n : ℕ) (r : Rank n) (B : Finset (Fin n)) (h : B.card < n) :
    ∃ y : Fin n, y ∉ B ∧ (∀ x : Fin n, r x < r y → x ∈ B) ∧
      checks n r B = 1 + ((univ.filter fun x => r x < r y).card : ℝ) := by
  have ne : (Bᶜ : Finset (Fin n)).Nonempty := card_pos.mp (by rw [card_compl, Fintype.card_fin]; omega)
  obtain ⟨y, hy, least⟩ := exists_min_image Bᶜ r ne
  have before (x : Fin n) (a : r x < r y) : x ∈ B := by
    by_contra b
    exact (not_lt_of_ge (least x (mem_compl.mpr b))) a
  refine ⟨y, mem_compl.mp hy, before, ?_⟩
  have mark (x : Fin n) (hx : x ∈ B) :
      first n r (insert x Bᶜ) x = if r x < r y then (1 : ℝ) else 0 := by
    have e : (∀ z ∈ insert x Bᶜ, r x ≤ r z) ↔ r x < r y := by
      constructor
      · intro a
        refine lt_of_le_of_ne (a y (mem_insert_of_mem hy)) ?_
        intro eq
        exact (mem_compl.mp hy) ((r.injective eq) ▸ hx)
      · intro a z hz
        rcases mem_insert.mp hz with eq | m
        · simp [eq]
        · exact a.le.trans (least z m)
    simp only [first, e]
  have filt : (B.filter fun x => r x < r y) = univ.filter fun x => r x < r y := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun a => ⟨before x a, a⟩⟩
  unfold checks
  rw [sum_congr rfl mark, ← sum_filter, filt, sum_const, nsmul_eq_mul, mul_one]

theorem one_first (n : ℕ) (S : Finset (Fin n)) (ne : S.Nonempty) (r : Rank n) :
    (∑ x ∈ S, first n r S x) = 1 := by
  obtain ⟨x, hx, least⟩ := exists_min_image S r ne
  rw [sum_eq_single_of_mem x hx]
  · simp [first, least]
  · intro y hy ny
    have no : ¬ (∀ z ∈ S, r y ≤ r z) := fun a =>
      ny (r.injective (le_antisymm (a x hx) (least y hy)))
    simp [first, no]

def pre (n : ℕ) (s : Rank n) : Rank n ≃ Rank n where
  toFun r := s.trans r
  invFun r := s.symm.trans r
  left_inv r := by ext x; simp
  right_inv r := by ext x; simp

def post (n : ℕ) (r : Rank n) : Rank n ≃ Rank n where
  toFun s := s.trans r
  invFun s := s.trans r.symm
  left_inv s := by ext x; simp
  right_inv s := by ext x; simp

theorem exchange (n : ℕ) (S : Finset (Fin n)) (x y : Fin n) (hx : x ∈ S) (hy : y ∈ S) :
    (∑ r : Rank n, first n r S x) = ∑ r : Rank n, first n r S y := by
  have closed (z : Fin n) (hz : z ∈ S) : Equiv.swap x y z ∈ S := by
    by_cases a : z = x
    · simpa [a] using hy
    by_cases b : z = y
    · simpa [b] using hx
    rw [Equiv.swap_apply_of_ne_of_ne a b]
    exact hz
  apply Fintype.sum_equiv (pre n (Equiv.swap x y))
  intro r
  have e : (∀ z ∈ S, r x ≤ r z) ↔
      (∀ z ∈ S, (pre n (Equiv.swap x y) r) y ≤ (pre n (Equiv.swap x y) r) z) := by
    change (∀ z ∈ S, r x ≤ r z) ↔ (∀ z ∈ S, r (Equiv.swap x y y) ≤ r (Equiv.swap x y z))
    rw [Equiv.swap_apply_right]
    constructor
    · exact fun a z hz => a _ (closed z hz)
    · intro a z hz
      simpa using a _ (closed z hz)
  simp only [first, e]

theorem first_count (n : ℕ) (S : Finset (Fin n)) (x : Fin n) (hx : x ∈ S) :
    (S.card : ℝ) * (∑ r : Rank n, first n r S x) = (Fintype.card (Rank n) : ℝ) := by
  calc
    _ = ∑ _y ∈ S, ∑ r : Rank n, first n r S x := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ y ∈ S, ∑ r : Rank n, first n r S y :=
      sum_congr rfl (fun y hy => exchange n S x y hx hy)
    _ = _ := by
      rw [sum_comm]
      simp_rw [one_first n S ⟨x, hx⟩]
      simp

theorem total_checks (n : ℕ) (B : Finset (Fin n)) :
    (∑ r : Rank n, checks n r B) = (Fintype.card (Rank n) : ℝ) * value n B.card := by
  have h : B.card ≤ n := by simpa using card_le_univ B
  have hr : (B.card : ℝ) ≤ n := by exact_mod_cast h
  have count (x : Fin n) (hx : x ∈ B) :
      ((n : ℝ) - B.card + 1) * (∑ r : Rank n, first n r (insert x Bᶜ) x) =
        (Fintype.card (Rank n) : ℝ) := by
    have a := first_count n (insert x Bᶜ) x (mem_insert_self ..)
    rw [card_insert_of_notMem (by simp [hx]), card_compl, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub h] at a
    exact a
  have balance : ((n : ℝ) - B.card + 1) *
      (∑ x ∈ B, ∑ r : Rank n, first n r (insert x Bᶜ) x) =
      (B.card : ℝ) * (Fintype.card (Rank n) : ℝ) := by
    rw [mul_sum, sum_congr rfl count, sum_const, nsmul_eq_mul]
  unfold checks value
  rw [sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ← mul_div_assoc, eq_div_iff (by linarith : (n : ℝ) - B.card + 1 ≠ 0)]
  linarith

theorem uniform_mass (n : ℕ) :
    (∀ r : Rank n, 0 ≤ uniform n r) ∧ (∑ r : Rank n, uniform n r) = 1 := by
  have pos : 0 < (Fintype.card (Rank n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Rank n))
  constructor
  · intro r
    exact div_nonneg zero_le_one pos.le
  · unfold uniform
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self pos.ne']

theorem uniform_mean (n : ℕ) (B : Finset (Fin n)) :
    (∑ r : Rank n, uniform n r * checks n r B) = value n B.card := by
  have pos : 0 < (Fintype.card (Rank n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Rank n))
  unfold uniform
  rw [← mul_sum, total_checks, ← mul_assoc, one_div, inv_mul_cancel₀ pos.ne', one_mul]

theorem relabel (n : ℕ) (B : Finset (Fin n)) (r s : Rank n) :
    checks n r (B.map s.toEmbedding) = checks n (s.trans r) B := by
  unfold checks
  rw [sum_map]
  apply congrArg (fun v : ℝ => 1 + v)
  apply sum_congr rfl
  intro x _
  have moved (y : Fin n) : s y ∈ insert (s x) (B.map s.toEmbedding)ᶜ ↔
      y ∈ insert x Bᶜ := by simp [mem_map]
  have e : (∀ z ∈ insert (s x) (B.map s.toEmbedding)ᶜ, r (s x) ≤ r z) ↔
      (∀ y ∈ insert x Bᶜ, (s.trans r) x ≤ (s.trans r) y) := by
    constructor
    · exact fun a y hy => a (s y) ((moved y).mpr hy)
    · intro a z hz
      obtain ⟨y, rfl⟩ := s.surjective z
      exact a y ((moved y).mp hz)
  change first n r (insert (s x) (B.map s.toEmbedding)ᶜ) (s x) =
    first n (s.trans r) (insert x Bᶜ) x
  simp only [first, e]

/-- Relabel a single k-set. Every deterministic order then has the same
average. Any mixture faces one fixed update with at least that mean. -/
theorem fixed_update (n k : ℕ) (hk : k < n)
    (p : Rank n → ℝ) (mass : ∑ r, p r = 1) :
    ∃ B : Finset (Fin n), B.card = k ∧ value n k ≤ ∑ r, p r * checks n r B := by
  obtain ⟨B, _, hb⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (show k ≤ (univ : Finset (Fin n)).card by simpa using hk.le)
  have equal (r : Rank n) :
      (∑ s : Rank n, checks n r (B.map s.toEmbedding)) =
        (Fintype.card (Rank n) : ℝ) * value n k := by
    calc
      _ = ∑ t : Rank n, checks n t B :=
        Fintype.sum_equiv (post n r) _ _ (fun s => relabel n B r s)
      _ = _ := by rw [total_checks, hb]
  obtain ⟨s, h⟩ := Randomization.minimax_lower
    (fun r s : Rank n => checks n r (B.map s.toEmbedding)) p mass (value n k) equal
  exact ⟨B.map s.toEmbedding, by rw [card_map, hb], h⟩

theorem minimax (n k : ℕ) (hk : k < n) :
    (∀ B : Finset (Fin n), B.card ≤ k →
      (∑ r : Rank n, uniform n r * checks n r B) ≤ value n k) ∧
    (∀ p : Rank n → ℝ, (∀ r, 0 ≤ p r) → (∑ r, p r = 1) →
      ∃ B : Finset (Fin n), B.card = k ∧ value n k ≤ ∑ r, p r * checks n r B) := by
  constructor
  · intro B hb
    have a : (B.card : ℝ) ≤ k := by exact_mod_cast hb
    have b : (k : ℝ) < n := by exact_mod_cast hk
    rw [uniform_mean]
    unfold value
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  · exact fun p _ mass => fixed_update n k hk p mass

end VolumeII.Inspection
