import DSProductCode
import DSPointThresholdDistance

/-!
# The point threshold is multiplicative under tensor products (umbrella v2.0, §F2)

The tensor product of codes with generator data `L₁ : ι₁ → κ₁ → K` and `L₂ : ι₂ → κ₂ → K` has
generator data `tensorGen L₁ L₂ (i₁, i₂) (j₁, j₂) = L₁ i₁ j₁ * L₂ i₂ j₂`. Its codewords, read as
matrices, have rows in the second code and columns in the first. The certified product weight
bound `weight2_ge` then gives distance `≥ d₁ * d₂`. The product of two minimum-weight points has
weight exactly `d₁ * d₂`. With `point_threshold`, the point threshold of the tensor code is
`d₁ * d₂`.
-/

namespace Nightfall.DistanceSaturation.PointThreshold

open MvPolynomial Finset

variable {K : Type*} [Field K] [DecidableEq K]

section General

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The codeword of the point `x`. -/
def codeword (L : ι → κ → K) (x : κ → K) : ι → K := fun i => ∑ j, L i j * x j

/-- The set of codewords. -/
def codeSet (L : ι → κ → K) : Set (ι → K) := Set.range (codeword L)

theorem codeword_zero (L : ι → κ → K) : codeword L 0 = 0 := by
  funext i; simp [codeword]

theorem weightAt_eq (L : ι → κ → K) (x : κ → K) :
    weightAt L x = Nightfall.DistanceSaturation.weight (codeword L x) := by
  unfold weightAt Nightfall.DistanceSaturation.weight codeword
  simp only [eval_form]

theorem minWeight_codeSet (L : ι → κ → K) (d : ℕ)
    (hdist : ∀ x : κ → K, x ≠ 0 → d ≤ weightAt L x) :
    Nightfall.DistanceSaturation.MinWeightGE (codeSet L) d := by
  rintro _ ⟨y, rfl⟩ hc
  have hy : y ≠ 0 := by
    rintro rfl; exact hc (codeword_zero L)
  rw [← weightAt_eq]
  exact hdist y hy

theorem eq_zero_of_codeword_eq_zero (L : ι → κ → K) (d : ℕ) (hd : 0 < d)
    (hdist : ∀ x : κ → K, x ≠ 0 → d ≤ weightAt L x) (y : κ → K)
    (hc : codeword L y = 0) : y = 0 := by
  by_contra h
  have := hdist y h
  rw [weightAt_eq, hc] at this
  simp [Nightfall.DistanceSaturation.weight] at this
  omega

end General

variable {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]

/-- Generator data of the tensor product code. -/
def tensorGen (L₁ : ι₁ → κ₁ → K) (L₂ : ι₂ → κ₂ → K) : ι₁ × ι₂ → κ₁ × κ₂ → K :=
  fun i j => L₁ i.1 j.1 * L₂ i.2 j.2

/-- A word on `ι₁ × ι₂` read as a matrix. -/
def toMatrix (v : ι₁ × ι₂ → K) : ι₁ → ι₂ → K := fun a b => v (a, b)

theorem weight_eq_weight2 (v : ι₁ × ι₂ → K) :
    Nightfall.DistanceSaturation.weight v =
      Nightfall.DistanceSaturation.weight2 (toMatrix v) := by
  simp only [Nightfall.DistanceSaturation.weight, Nightfall.DistanceSaturation.weight2, toMatrix]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  convert (Finset.card_filter (fun j => v (i, j) ≠ 0) univ).symm using 2
  ext j
  simp

/-- Rows of a tensor codeword are codewords of the second code. -/
theorem row_codeword (L₁ : ι₁ → κ₁ → K) (L₂ : ι₂ → κ₂ → K) (x : κ₁ × κ₂ → K) (a : ι₁) :
    toMatrix (codeword (tensorGen L₁ L₂) x) a =
      codeword L₂ (fun j₂ => ∑ j₁, L₁ a j₁ * x (j₁, j₂)) := by
  funext b
  simp only [toMatrix, codeword]
  rw [Fintype.sum_prod_type]
  simp only [tensorGen]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j₂ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j₁ _ => ?_)
  ring

/-- Columns of a tensor codeword are codewords of the first code. -/
theorem col_codeword (L₁ : ι₁ → κ₁ → K) (L₂ : ι₂ → κ₂ → K) (x : κ₁ × κ₂ → K) (b : ι₂) :
    Nightfall.DistanceSaturation.col (toMatrix (codeword (tensorGen L₁ L₂) x)) b =
      codeword L₁ (fun j₁ => ∑ j₂, L₂ b j₂ * x (j₁, j₂)) := by
  funext a
  simp only [Nightfall.DistanceSaturation.col, toMatrix, codeword]
  rw [Fintype.sum_prod_type]
  simp only [tensorGen]
  refine Finset.sum_congr rfl (fun j₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j₂ _ => ?_)
  ring

/-- **Tensor distance.** Distances `d₁`, `d₂` give distance `≥ d₁ * d₂` for the tensor code. -/
theorem tensor_distance (L₁ : ι₁ → κ₁ → K) (L₂ : ι₂ → κ₂ → K) (d₁ d₂ : ℕ)
    (hd₁ : ∀ x : κ₁ → K, x ≠ 0 → d₁ ≤ weightAt L₁ x)
    (hd₂ : ∀ x : κ₂ → K, x ≠ 0 → d₂ ≤ weightAt L₂ x) :
    ∀ x : κ₁ × κ₂ → K, x ≠ 0 → d₁ * d₂ ≤ weightAt (tensorGen L₁ L₂) x := by
  intro x hx
  rcases Nat.eq_zero_or_pos d₁ with h1 | h1
  · subst h1; simp
  rcases Nat.eq_zero_or_pos d₂ with h2 | h2
  · subst h2; simp
  rw [weightAt_eq, weight_eq_weight2]
  apply Nightfall.DistanceSaturation.weight2_ge (codeSet L₁) (codeSet L₂) d₁ d₂
    (minWeight_codeSet L₁ d₁ hd₁) (minWeight_codeSet L₂ d₂ hd₂)
  · intro a; rw [row_codeword]; exact ⟨_, rfl⟩
  · intro b; rw [col_codeword]; exact ⟨_, rfl⟩
  · intro hw
    apply hx
    funext p
    obtain ⟨j₁, j₂⟩ := p
    have hrow : ∀ a, (fun j₂ => ∑ j₁, L₁ a j₁ * x (j₁, j₂)) = 0 := fun a =>
      eq_zero_of_codeword_eq_zero L₂ d₂ h2 hd₂ _ (by
        have := congrFun hw a
        rw [row_codeword] at this
        exact this)
    have hcolz : (fun j₁ => x (j₁, j₂)) = 0 :=
      eq_zero_of_codeword_eq_zero L₁ d₁ h1 hd₁ _ (by
        funext a
        exact congrFun (hrow a) j₂)
    exact congrFun hcolz j₁

/-- The product of two points. -/
def prodPoint (x₁ : κ₁ → K) (x₂ : κ₂ → K) : κ₁ × κ₂ → K := fun j => x₁ j.1 * x₂ j.2

theorem codeword_prodPoint (L₁ : ι₁ → κ₁ → K) (L₂ : ι₂ → κ₂ → K) (x₁ : κ₁ → K)
    (x₂ : κ₂ → K) :
    codeword (tensorGen L₁ L₂) (prodPoint x₁ x₂) =
      fun p => codeword L₁ x₁ p.1 * codeword L₂ x₂ p.2 := by
  funext p
  simp only [codeword]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [tensorGen, prodPoint]
  refine Finset.sum_congr rfl (fun j₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j₂ _ => ?_)
  ring

/-- **Weights multiply on product points.** -/
theorem weightAt_prodPoint (L₁ : ι₁ → κ₁ → K) (L₂ : ι₂ → κ₂ → K) (x₁ : κ₁ → K)
    (x₂ : κ₂ → K) :
    weightAt (tensorGen L₁ L₂) (prodPoint x₁ x₂) = weightAt L₁ x₁ * weightAt L₂ x₂ := by
  rw [weightAt_eq, weightAt_eq, weightAt_eq, codeword_prodPoint]
  unfold Nightfall.DistanceSaturation.weight
  rw [← Finset.card_product]
  congr 1
  ext ⟨a, b⟩
  simp [mul_eq_zero, not_or]

theorem prodPoint_ne_zero (x₁ : κ₁ → K) (x₂ : κ₂ → K) (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) :
    prodPoint x₁ x₂ ≠ 0 := by
  obtain ⟨j₁, hj₁⟩ : ∃ j, x₁ j ≠ 0 := by
    by_contra h; push_neg at h; exact h₁ (funext h)
  obtain ⟨j₂, hj₂⟩ : ∃ j, x₂ j ≠ 0 := by
    by_contra h; push_neg at h; exact h₂ (funext h)
  intro h
  have := congrFun h (j₁, j₂)
  simp only [prodPoint, Pi.zero_apply] at this
  exact mul_ne_zero hj₁ hj₂ this

/-- **§F2: the point threshold of a tensor code is the product.** If the factors have minimum
distance exactly `d₁` and `d₂`, then products of `r` distinct forms of the tensor code generate
`𝔪 ^ r` exactly when `r ≤ d₁ * d₂`. -/
theorem tensor_point_threshold (L₁ : ι₁ → κ₁ → K) (L₂ : ι₂ → κ₂ → K) (d₁ d₂ : ℕ)
    (hd₁ : ∀ x : κ₁ → K, x ≠ 0 → d₁ ≤ weightAt L₁ x)
    (hd₂ : ∀ x : κ₂ → K, x ≠ 0 → d₂ ≤ weightAt L₂ x)
    (ha₁ : ∃ x : κ₁ → K, x ≠ 0 ∧ weightAt L₁ x = d₁)
    (ha₂ : ∃ x : κ₂ → K, x ≠ 0 ∧ weightAt L₂ x = d₂) :
    (∀ r, r ≤ d₁ * d₂ → prodIdeal (tensorGen L₁ L₂) univ r =
        (maxIdeal : Ideal (MvPolynomial (κ₁ × κ₂) K)) ^ r) ∧
    (∀ r, d₁ * d₂ < r → prodIdeal (tensorGen L₁ L₂) univ r ≠
        (maxIdeal : Ideal (MvPolynomial (κ₁ × κ₂) K)) ^ r) := by
  obtain ⟨hle, hgt⟩ := point_threshold (tensorGen L₁ L₂) (d₁ * d₂)
    (tensor_distance L₁ L₂ d₁ d₂ hd₁ hd₂)
  obtain ⟨x₁, hx₁, hw₁⟩ := ha₁
  obtain ⟨x₂, hx₂, hw₂⟩ := ha₂
  exact ⟨hle, hgt ⟨prodPoint x₁ x₂, prodPoint_ne_zero x₁ x₂ hx₁ hx₂,
    by rw [weightAt_prodPoint, hw₁, hw₂]⟩⟩

end Nightfall.DistanceSaturation.PointThreshold
