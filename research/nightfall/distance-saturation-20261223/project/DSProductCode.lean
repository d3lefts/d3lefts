import Mathlib

/-!
# Product codes: weight, information sets and minimum-weight words

Finite combinatorial core for the flagship's tensor laws (umbrella v2.0 §F2) and for
`distance-saturation-20261223/THEOREM.md`, Theorem DS(c).

A word of the tensor product of two codes is modelled as a matrix `w : m → n → α` whose rows lie
in `C₂` and whose columns lie in `C₁`. No linearity is assumed: the statements use only the
minimum nonzero weight of each factor and the information-set property.

* `weight2_ge`: every nonzero such matrix has weight at least `d₁ * d₂`.
* `tensor_infoSet`: if `A` and `B` are information sets for `C₁` and `C₂`, a matrix vanishing on
  `A × B` is zero.
* `minWeight_rankOne`: over `ZMod 2`, a matrix of weight exactly `d₁ * d₂` is the indicator of a
  rectangle with sides `d₁` and `d₂` (the minimum-weight words are rank-one products).

DS(a), the universal distance lower bound for code-state determination, is already
kernel-certified as `Nightfall.GBC.marginal_eq_below_distance` (run 46573049299); it is not
re-proved here.
-/

namespace Nightfall.DistanceSaturation

open Finset

variable {α : Type*} [Zero α] [DecidableEq α]

/-- Hamming weight of a word. -/
def weight {ι : Type*} [Fintype ι] (v : ι → α) : ℕ :=
  (univ.filter fun j => v j ≠ 0).card

/-- Every nonzero word of `C` has weight at least `d`. -/
def MinWeightGE {ι : Type*} [Fintype ι] (C : Set (ι → α)) (d : ℕ) : Prop :=
  ∀ c ∈ C, c ≠ 0 → d ≤ weight c

/-- `S` is an information set for `C`: a word of `C` that vanishes on `S` is zero. -/
def InfoSet {ι : Type*} (C : Set (ι → α)) (S : Set ι) : Prop :=
  ∀ c ∈ C, (∀ j ∈ S, c j = 0) → c = 0

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Column `j` of a matrix. -/
def matCol (w : m → n → α) (j : n) : m → α := fun i => w i j

/-- Number of nonzero entries of a matrix, counted row by row. -/
def weight2 (w : m → n → α) : ℕ := ∑ i, weight (w i)

/-- Counting by columns gives the same number. -/
theorem weight2_eq_sum_cols (w : m → n → α) : weight2 w = ∑ j, weight (matCol w j) := by
  unfold weight2 weight matCol
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- The rows of a nonzero matrix with columns in `C₁` include at least `d₁` nonzero ones. -/
theorem card_nonzero_rows_ge (C₁ : Set (m → α)) (d₁ : ℕ) (h₁ : MinWeightGE C₁ d₁)
    (w : m → n → α) (hcol : ∀ j, matCol w j ∈ C₁) (hw : w ≠ 0) :
    d₁ ≤ (univ.filter fun i => w i ≠ 0).card := by
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, w i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hw (funext fun i => funext fun j => h i j)
  have hcol₀ : matCol w j₀ ≠ 0 := fun h => hij (by simpa [matCol] using congrFun h i₀)
  refine (h₁ _ (hcol j₀) hcol₀).trans ?_
  unfold weight
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro h₀
  exact hi (by simp [matCol, h₀])

/-- The nonzero rows of a matrix with rows in `C₂` each carry weight at least `d₂`. -/
theorem sum_nonzero_rows_ge (C₂ : Set (n → α)) (d₂ : ℕ) (h₂ : MinWeightGE C₂ d₂)
    (w : m → n → α) (hrow : ∀ i, w i ∈ C₂) :
    (univ.filter fun i => w i ≠ 0).card * d₂ ≤
      ∑ i ∈ univ.filter (fun i => w i ≠ 0), weight (w i) := by
  have h := Finset.card_nsmul_le_sum (univ.filter fun i => w i ≠ 0)
    (fun i => weight (w i)) d₂ (by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact h₂ _ (hrow i) hi)
  simpa [smul_eq_mul] using h

/-- **Product weight bound.** A nonzero matrix with rows in `C₂` and columns in `C₁` has weight
at least `d₁ * d₂`. -/
theorem weight2_ge (C₁ : Set (m → α)) (C₂ : Set (n → α)) (d₁ d₂ : ℕ)
    (h₁ : MinWeightGE C₁ d₁) (h₂ : MinWeightGE C₂ d₂)
    (w : m → n → α) (hrow : ∀ i, w i ∈ C₂) (hcol : ∀ j, matCol w j ∈ C₁) (hw : w ≠ 0) :
    d₁ * d₂ ≤ weight2 w := by
  have hR := card_nonzero_rows_ge C₁ d₁ h₁ w hcol hw
  have hS := sum_nonzero_rows_ge C₂ d₂ h₂ w hrow
  have hsub : ∑ i ∈ univ.filter (fun i => w i ≠ 0), weight (w i) ≤ ∑ i, weight (w i) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc d₁ * d₂ ≤ (univ.filter fun i => w i ≠ 0).card * d₂ := Nat.mul_le_mul_right _ hR
    _ ≤ _ := hS
    _ ≤ _ := hsub

/-- **Information sets tensorize.** If `A`, `B` are information sets of `C₁`, `C₂`, a matrix with
rows in `C₂` and columns in `C₁` that vanishes on `A × B` is zero. -/
theorem tensor_infoSet (C₁ : Set (m → α)) (C₂ : Set (n → α)) (A : Set m) (B : Set n)
    (h₁ : InfoSet C₁ A) (h₂ : InfoSet C₂ B)
    (w : m → n → α) (hrow : ∀ i, w i ∈ C₂) (hcol : ∀ j, matCol w j ∈ C₁)
    (hzero : ∀ i ∈ A, ∀ j ∈ B, w i j = 0) : w = 0 := by
  have hA : ∀ i ∈ A, w i = 0 := fun i hi => h₂ _ (hrow i) (fun j hj => hzero i hi j hj)
  funext i j
  have hc : matCol w j = 0 := h₁ _ (hcol j) (fun i' hi' => by simp [matCol, hA i' hi'])
  simpa [matCol] using congrFun hc i

/-! ## Minimum-weight words of binary product codes are rank-one -/

theorem zmod2_eq_one_of_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  revert x; decide

/-- **Minimum-weight words are rectangles.** Over `ZMod 2`, a nonzero matrix with rows in `C₂`,
columns in `C₁` and weight exactly `d₁ * d₂` is the indicator of `A × B` with `|A| = d₁` and
`|B| = d₂`. -/
theorem minWeight_rankOne (C₁ : Set (m → ZMod 2)) (C₂ : Set (n → ZMod 2)) (d₁ d₂ : ℕ)
    (h₁ : MinWeightGE C₁ d₁) (h₂ : MinWeightGE C₂ d₂)
    (w : m → n → ZMod 2) (hrow : ∀ i, w i ∈ C₂) (hcol : ∀ j, matCol w j ∈ C₁) (hw : w ≠ 0)
    (heq : weight2 w = d₁ * d₂) :
    ∃ (A : Finset m) (B : Finset n), A.card = d₁ ∧ B.card = d₂ ∧
      ∀ i j, w i j = if i ∈ A ∧ j ∈ B then 1 else 0 := by
  set A : Finset m := univ.filter fun i => w i ≠ 0 with hA
  set B : Finset n := univ.filter fun j => matCol w j ≠ 0 with hB
  -- the transpose has rows `matCol w j` and columns `w i`
  set wt : n → m → ZMod 2 := fun j i => w i j with hwt
  have hwt_row : ∀ j, wt j = matCol w j := fun j => rfl
  have hwt_col : ∀ i, matCol wt i = w i := fun i => rfl
  have hwt0 : wt ≠ 0 := by
    intro h; apply hw; funext i j; exact congrFun (congrFun h j) i
  have hwt_weight : weight2 wt = weight2 w := by
    rw [weight2_eq_sum_cols w]; rfl
  -- row-side chain
  have hR := card_nonzero_rows_ge C₁ d₁ h₁ w hcol hw
  have hS := sum_nonzero_rows_ge C₂ d₂ h₂ w hrow
  have hsub : ∑ i ∈ A, weight (w i) ≤ weight2 w :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  -- column-side chain, through the transpose
  have hR' : d₂ ≤ (univ.filter fun j => wt j ≠ 0).card :=
    card_nonzero_rows_ge C₂ d₂ h₂ wt (fun i => by rw [hwt_col]; exact hrow i) hwt0
  have hS' := sum_nonzero_rows_ge C₁ d₁ h₁ wt (fun j => by rw [hwt_row]; exact hcol j)
  have hsub' : ∑ j ∈ univ.filter (fun j => wt j ≠ 0), weight (wt j) ≤ weight2 wt :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hBeq : (univ.filter fun j => wt j ≠ 0) = B := by
    rw [hB]; rfl
  rw [hBeq] at hR' hS' hsub'
  -- positivity of both distances
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, w i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hw (funext fun i => funext fun j => h i j)
  have hpos : 0 < weight2 w := by
    have h1 : 0 < weight (w i₀) := by
      unfold weight
      exact Finset.card_pos.mpr ⟨j₀, by simp [hij]⟩
    exact lt_of_lt_of_le h1
      (Finset.single_le_sum (f := fun i => weight (w i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i₀))
  have hd₁ : 0 < d₁ := Nat.pos_of_ne_zero (fun h => by simp [h] at heq; omega)
  have hd₂ : 0 < d₂ := Nat.pos_of_ne_zero (fun h => by simp [h] at heq; omega)
  -- exact cardinalities
  have hAcard : A.card = d₁ := by
    have : A.card * d₂ ≤ d₁ * d₂ := by rw [← heq]; exact hS.trans hsub
    exact le_antisymm (Nat.le_of_mul_le_mul_right this hd₂) hR
  have hBcard : B.card = d₂ := by
    have : B.card * d₁ ≤ d₂ * d₁ := by
      rw [Nat.mul_comm d₂ d₁, ← heq, ← hwt_weight]; exact hS'.trans hsub'
    exact le_antisymm (Nat.le_of_mul_le_mul_right this hd₁) hR'
  -- every nonzero row has weight exactly d₂
  have hsumA : ∑ i ∈ A, weight (w i) = ∑ i ∈ A, d₂ := by
    apply le_antisymm
    · rw [Finset.sum_const, smul_eq_mul, hAcard, ← heq]; exact hsub
    · rw [Finset.sum_const, smul_eq_mul]; exact hS
  have hrowA : ∀ i ∈ A, weight (w i) = d₂ := by
    have := (Finset.sum_eq_sum_iff_of_le (s := A) (f := fun _ => d₂)
      (g := fun i => weight (w i)) (fun i hi => by
        simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact h₂ _ (hrow i) hi)).mp hsumA.symm
    exact fun i hi => (this i hi).symm
  -- the support of a nonzero row is exactly B
  have hsupp : ∀ i ∈ A, (univ.filter fun j => w i j ≠ 0) = B := by
    intro i hi
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h0; exact hj (by simpa [matCol] using congrFun h0 i)
    · rw [hBcard]; exact (hrowA i hi).ge
  refine ⟨A, B, hAcard, hBcard, fun i j => ?_⟩
  by_cases hi : i ∈ A
  · have hmem : (w i j ≠ 0) ↔ j ∈ B := by
      rw [← hsupp i hi]; simp
    by_cases hj : j ∈ B
    · rw [if_pos ⟨hi, hj⟩]; exact zmod2_eq_one_of_ne_zero _ (hmem.mpr hj)
    · rw [if_neg (fun h => hj h.2)]
      by_contra hne; exact hj (hmem.mp hne)
  · rw [if_neg (fun h => hi h.1)]
    have : w i = 0 := by
      by_contra hne
      exact hi (by simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]; exact hne)
    simp [this]

end Nightfall.DistanceSaturation
