import TensorCover
import Model

/-!
# Theorem 1 (Direct primitive extension), manuscript v2.1

`G x_S = x_{r(S)}` with `r(S)` the lexicographically first minimum-cardinality
subset of `S` with the same XOR. `G` is linear, idempotent, maps onto the
primitive-support subspace, does not increase degree, agrees with `P` on the
tensor code, and `‖G P‖∞ ≤ W_h(q,L) ‖P‖∞` with `W_h` from (9);
`W_h = 1` for `h ≤ 2` and `W_h = O_{q,h}(L^{h-2})`.
-/

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval sign)
open Nightfall.TensorCharacterV12.Selector (monomial)
open Nightfall.TensorCharacterV12.Wave4 (prefixTensor Coord)
open Nightfall.TensorCharacterV21 (canonicalCoeffs reduce reduce_best Best F2
  binaryChar pair secretSigns)
set_option maxHeartbeats 20000000
noncomputable section

section General
variable {I : Type*} [Fintype I] [LinearOrder I] {P : Type*}

/-- The map `G` as a real-linear map on coefficient vectors. -/
def Gmap (g : I → P → F2) : Coeff I →ₗ[ℝ] Coeff I where
  toFun := canonicalCoeffs g
  map_add' a b := by
    funext T
    simp only [canonicalCoeffs, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    split_ifs <;> simp
  map_smul' r a := by
    funext T
    simp only [canonicalCoeffs, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    split_ifs <;> simp

theorem Gmap_apply (g : I → P → F2) (c : Coeff I) : Gmap g c = canonicalCoeffs g c := rfl

/-- The coefficient vector of the monomial `x_S`. -/
def monoC (S : Finset I) : Coeff I := fun T => if T = S then 1 else 0

theorem G_monomial (g : I → P → F2) (S : Finset I) :
    canonicalCoeffs g (monoC S) = monoC (reduce g S) := by
  funext T
  unfold canonicalCoeffs monoC
  rw [Finset.sum_eq_single S]
  · by_cases h : reduce g S = T
    · simp [h]
    · simp [h, Ne.symm h]
  · intro S' _ hS'
    simp [hS']
  · simp

theorem G_idempotent (g : I → P → F2) (c : Coeff I) :
    canonicalCoeffs g (canonicalCoeffs g c) = canonicalCoeffs g c := by
  funext T
  unfold canonicalCoeffs
  have h1 : ∀ S : Finset I, (if reduce g S = T then
      (∑ S' : Finset I, if reduce g S' = S then c S' else 0) else 0) =
      ∑ S' : Finset I, if reduce g S' = S ∧ reduce g S = T then c S' else 0 := by
    intro S
    split_ifs with h
    · apply Finset.sum_congr rfl
      intro S' _
      by_cases h' : reduce g S' = S <;> simp [h, h']
    · symm
      apply Finset.sum_eq_zero
      intro S' _
      simp [h]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S' _
  rw [Finset.sum_eq_single (reduce g S')]
  · simp [Nightfall.TensorCharacterV21.reduce_idempotent]
  · intro S _ hS
    simp [Ne.symm hS]
  · simp

theorem G_primitive (g : I → P → F2) (c : Coeff I) (T : Finset I)
    (hT : ¬ Nightfall.TensorCharacterV21.Primitive g T) : canonicalCoeffs g c T = 0 :=
  Nightfall.TensorCharacterV21.canonical_coeffs_primitive g c T hT

theorem G_fixed (g : I → P → F2) (c : Coeff I)
    (hc : ∀ S, ¬ Nightfall.TensorCharacterV21.Primitive g S → c S = 0) :
    canonicalCoeffs g c = c := by
  funext T
  unfold canonicalCoeffs
  rw [Finset.sum_eq_single T]
  · by_cases hp : Nightfall.TensorCharacterV21.Primitive g T
    · rw [Nightfall.TensorCharacterV21.reduce_fixed g T hp]
      simp
    · rw [hc T hp]
      simp
  · intro S _ hST
    by_cases hp : Nightfall.TensorCharacterV21.Primitive g S
    · rw [Nightfall.TensorCharacterV21.reduce_fixed g S hp]
      simp [hST]
    · rw [hc S hp]
      simp
  · simp

theorem G_degree (g : I → P → F2) (c : Coeff I) (h : ℕ) (hc : Degree c h) :
    Degree (canonicalCoeffs g c) h :=
  fun T hT => Nightfall.TensorCharacterV21.canonical_coeffs_degree g c h hc T hT

variable [Fintype P]

/-- Cube evaluation at the sign assignment of a secret. -/
theorem ambient_code (g : I → P → F2) (s : P → F2) (c : Coeff I) :
    ambientEval (secretSigns g s) c = ∑ S, c S * binaryChar (pair s (∑ i ∈ S, g i)) := by
  rw [ambientEval_def]
  apply Finset.sum_congr rfl
  intro S _
  congr 1
  exact Nightfall.TensorCharacterV21.actual_walsh_model g s S

/-- `G(P)(x(s)) = P(x(s))` for every secret. -/
theorem G_code (g : I → P → F2) (s : P → F2) (c : Coeff I) :
    ambientEval (secretSigns g s) (canonicalCoeffs g c) = ambientEval (secretSigns g s) c := by
  rw [ambient_code, ambient_code]
  exact Nightfall.TensorCharacterV21.canonical_coeffs_code g c (fun v => binaryChar (pair s v))

end General

/-! ## The explicit constant -/

theorem Wt_small (h Q L : ℕ) (hh : h ≤ 2) : Wt h Q L = 1 := by
  unfold Wt Wabs
  have : h / 3 = 0 := by omega
  rw [this]
  simp

theorem Aop_le (h Q L u : ℕ) (hL : 1 ≤ L) (hu : 2 ≤ u) :
    Aop h Q L u ≤ (2 * (h:ℝ)^2 * Ch h * ((Q^(u-2)).choose u : ℝ) * ((u-1 : ℕ) : ℝ)) *
      (L:ℝ)^(u-2) := by
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hsum : (∑ j ∈ range (min L (u-2) + 1), (L.choose j : ℝ)) ≤
      ((u-1 : ℕ) : ℝ) * (L:ℝ)^(u-2) := by
    calc
      (∑ j ∈ range (min L (u-2) + 1), (L.choose j : ℝ))
          ≤ ∑ j ∈ range (min L (u-2) + 1), (L:ℝ)^(u-2) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ u - 2 := by
          have := Finset.mem_range.mp hj
          omega
        calc (L.choose j : ℝ) ≤ (L:ℝ)^j := by exact_mod_cast Nat.choose_le_pow L j
          _ ≤ (L:ℝ)^(u-2) := pow_le_pow_right₀ hL1 hj'
      _ ≤ ((u-1 : ℕ) : ℝ) * (L:ℝ)^(u-2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show min L (u-2) + 1 ≤ u - 1 by omega)
  have hpos : 0 ≤ 2 * (h:ℝ)^2 * Ch h * ((Q^(u-2)).choose u : ℝ) := by
    unfold Ch
    positivity
  unfold Aop
  calc
    2 * (h:ℝ)^2 * Ch h * ((Q^(u-2)).choose u : ℝ) *
        (∑ j ∈ range (min L (u-2) + 1), (L.choose j : ℝ))
        ≤ 2 * (h:ℝ)^2 * Ch h * ((Q^(u-2)).choose u : ℝ) *
          (((u-1 : ℕ) : ℝ) * (L:ℝ)^(u-2)) := mul_le_mul_of_nonneg_left hsum hpos
    _ = _ := by ring

/-- `W_h(q,L) = O_{q,h}(L^{h-2})` for `h ≥ 3`. -/
theorem Wt_poly (h Q : ℕ) (hh : 3 ≤ h) :
    ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L → Wt h Q L ≤ C * (L:ℝ)^(h-2) := by
  let a : ℕ → ℝ := fun u =>
    2 * (h:ℝ)^2 * Ch h * ((Q^(u-2)).choose u : ℝ) * ((u-1 : ℕ) : ℝ)
  refine ⟨1 + ∑ k ∈ Finset.Icc 1 (h/3), (1 / (k.factorial : ℝ)) *
      ∑ u ∈ sizeVecs k h, (k:ℝ)^(∑ i, u i) * ∏ i, a (u i), ?_⟩
  intro L hL
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hpow : ∀ e ≤ h - 2, (L:ℝ)^e ≤ (L:ℝ)^(h-2) := fun e he => pow_le_pow_right₀ hL1 he
  unfold Wt Wabs blockTerm
  rw [add_mul, one_mul, Finset.sum_mul]
  apply add_le_add (by simpa using hpow 0 (by omega))
  apply Finset.sum_le_sum
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u hu
  obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
  have hu1' : ∀ i, 3 ≤ u i ∧ u i ≤ h := fun i =>
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu1 i)
  have hA : ∏ i, Aop h Q L (u i) ≤ ∏ i, (a (u i) * (L:ℝ)^(u i - 2)) :=
    Finset.prod_le_prod₀ (fun i _ => Aop_nonneg _ _ _ _)
      (fun i _ => Aop_le h Q L (u i) hL (by have := hu1' i; omega))
  have hprod : ∏ i, (a (u i) * (L:ℝ)^(u i - 2)) =
      (∏ i, a (u i)) * (L:ℝ)^(∑ i, (u i - 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hexp : ∑ i, (u i - 2) ≤ h - 2 := by
    have h1 : ∑ i, (u i - 2) + ∑ _i : Fin k, 2 = ∑ i, u i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have := hu1' i
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    omega
  have ha0 : 0 ≤ ∏ i, a (u i) := Finset.prod_nonneg fun i _ => by
    simp only [a, Ch]
    positivity
  calc
    (k:ℝ)^(∑ i, u i) * ∏ i, Aop h Q L (u i)
        ≤ (k:ℝ)^(∑ i, u i) * ((∏ i, a (u i)) * (L:ℝ)^(∑ i, (u i - 2))) := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left hA (by positivity)
    _ ≤ (k:ℝ)^(∑ i, u i) * ((∏ i, a (u i)) * (L:ℝ)^(h-2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (hpow _ hexp) ha0
    _ = (k:ℝ)^(∑ i, u i) * (∏ i, a (u i)) * (L:ℝ)^(h-2) := by ring

/-! ## Theorem 1 -/

section Main
variable {I K : Type*} [Fintype I] [LinearOrder I] [Fintype K] [DecidableEq K]

/-- **Theorem 1 (Direct primitive extension).** For binary pure-tensor rows with
nonzero factors (any subset of distinct pure tensors; no closure condition) and
every `h`, the canonical map `G x_S = x_{r(S)}` is a linear idempotent map onto
the primitive-support subspace, does not increase degree, agrees with `P` on
every secret, and satisfies `‖G P‖∞ ≤ W_h(q,L) ‖P‖∞` with `W_h` as in (9). -/
theorem direct_primitive_extension (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j, f i j ≠ 0) (hinj : Function.Injective (prefixTensor f L))
    (hK : 1 ≤ Fintype.card K) (h : ℕ) :
    let g := prefixTensor f L
    (∀ S, canonicalCoeffs g (monoC S) = monoC (reduce g S)) ∧
    (∀ S, Best g S (reduce g S)) ∧
    (∀ c, Gmap g (Gmap g c) = Gmap g c) ∧
    (∀ c T, ¬ Nightfall.TensorCharacterV21.Primitive g T → Gmap g c T = 0) ∧
    (∀ c, (∀ S, ¬ Nightfall.TensorCharacterV21.Primitive g S → c S = 0) → Gmap g c = c) ∧
    (∀ c, Degree c h → Degree (Gmap g c) h) ∧
    (∀ c (s : Coord K L → F2),
      ambientEval (secretSigns g s) (Gmap g c) = ambientEval (secretSigns g s) c) ∧
    (∀ c M, Degree c h → 0 ≤ M → Bounded c M →
      ∀ x, |ambientEval x (Gmap g c)| ≤ Wt h (Qn K) L * M) := by
  intro g
  exact ⟨G_monomial g, reduce_best g, G_idempotent g, G_primitive g, G_fixed g,
    fun c hc => G_degree g c h hc, fun c s => G_code g s c,
    fun c M hc hM hbd x => tensor_norm_bound f L hb hinj hK h c hc M hM hbd x⟩

end Main
end
end Nightfall.TC21
