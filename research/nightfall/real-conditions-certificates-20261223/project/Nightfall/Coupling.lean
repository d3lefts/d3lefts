import Nightfall.Functor
import Nightfall.CalculusOrders

/-!
# Coupling (v3.1 Chapter 8): no amplification (Proposition 8.1), coupling gains stop at the
saturation length (Proposition 8.2), and the up-set property of saturation lengths
(Corollary 5.3, the "if" direction)

* `saturated_of_extension`: if `(A, Φ)` is saturated at `i` and every coordinate of `Φ` is a
  coordinate of the affine code `Φ'`, then `(A, Φ')` is saturated at `i`. Hence the lengths at
  which nested codes are saturated through `r` form an up-set.
* `coupling_limit` (**Proposition 8.2**): if both factors are saturated through `r`, then the
  block code reaches `I(A × B)^⟨r⟩` (given the named hypothesis that this differential power is
  the binomial sum, which is (ZN) with (HNTT)), and every affine code `Θ` of any length on
  the product has `J_r(A × B; Θ) ⊆ J_r(A × B; Φ ⊕ Ψ)`.
* `no_amplification` (**Proposition 8.1**): along a diagonal arc on the `k`-fold block composite,
  `e^{(k)}_r ≥ r μ_r`, stated without division: if `m i ≤ q e_i` for `1 ≤ i ≤ r`, then
  `m r ≤ q e^{(k)}_r`.
-/

open MvPolynomial Nightfall.Recoverability Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.Calculus

variable {K : Type} [Field K] [DecidableEq K]

section Saturation

variable [CharZero K] {ι ι' κ ν : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype ν]
  {p q : ℕ}

/-- Saturation propagates to longer codes that contain the old coordinates. -/
theorem saturated_of_extension {α : Type} (φ : ι → MvPolynomial α K) (φ' : ι' → MvPolynomial α K)
    (hφ' : IsAffineCode φ') (e : ι → ι') (he : Function.Injective e) (hφe : ∀ i, φ i = φ' (e i))
    (A : Set (α → K)) {i : ℕ} (h : obstruction φ A i = diffPow A i) :
    obstruction φ' A i = diffPow A i :=
  le_antisymm (obstruction_le_diffPow φ' hφ' A i)
    (h ▸ obstruction_mono_code φ φ' e he hφe A i)

/-- **Proposition 8.2 (coupling gains stop at the saturation length).** -/
theorem coupling_limit (φ : ι → MvPolynomial (Fin p) K) (ψ : κ → MvPolynomial (Fin q) K)
    (hφ : IsAffineCode φ) (hψ : IsAffineCode ψ) (A : Set (Fin p → K)) (B : Set (Fin q → K))
    (hA : A.Nonempty) (hB : B.Nonempty) (hIA : vanishingIdeal A ≠ ⊥) (hIB : vanishingIdeal B ≠ ⊥)
    (r : ℕ) (hsatA : ∀ i ≤ r, obstruction φ A i = diffPow A i)
    (hsatB : ∀ j ≤ r, obstruction ψ B j = diffPow B j)
    (hZNH : diffPow (prodSet A B) r = conv (diffPow A) (diffPow B) r)
    (Θ : ν → MvPolynomial (Fin p ⊕ Fin q) K) (hΘ : IsAffineCode Θ) :
    obstruction (blockCode φ ψ) (prodSet A B) r = diffPow (prodSet A B) r ∧
      obstruction Θ (prodSet A B) r ≤ obstruction (blockCode φ ψ) (prodSet A B) r := by
  have hblock : obstruction (blockCode φ ψ) (prodSet A B) r = diffPow (prodSet A B) r := by
    rw [hZNH]
    exact (saturation_iff φ ψ hφ hψ A B hA hB hIA hIB r).mpr ⟨hsatA, hsatB⟩
  exact ⟨hblock, hblock ▸ obstruction_le_diffPow Θ hΘ (prodSet A B) r⟩

end Saturation

section NoAmplification

variable {k : ℕ} {σ ι : Type} [Fintype ι]

theorem idealOrder_iSup_ge {R : Type*} [CommRing R] (ψ : R →+* PowerSeries K) {β : Sort*}
    (J : β → Ideal R) (t : ℕ∞) (h : ∀ b, t ≤ idealOrder ψ (J b)) : t ≤ idealOrder ψ (⨆ b, J b) := by
  rw [le_idealOrder_iff]
  exact iSup_le fun b => (le_idealOrder_iff ψ).mp (h b)

/-- **Proposition 8.1 (no amplification under independent composition).** Let `e_i` be the
encoded orders of `(A, Φ)` along an arc `ψ₀`, and let `ψ` be a diagonal arc on the `k`-fold
block composite (`ψ ∘ (row v) = ψ₀` for every row). If `m · i ≤ q · e_i` for `1 ≤ i ≤ r`
(that is, `m/q ≤ μ_r = min_{i≤r} e_i/i`), then `m · r ≤ q · e^{(k)}_r`. -/
theorem no_amplification (φ : ι → MvPolynomial σ K) (A : Set (σ → K))
    (ψ₀ : MvPolynomial σ K →+* PowerSeries K)
    (ψ : MvPolynomial (Σ _ : Fin k, σ) K →+* PowerSeries K)
    (hψ : ∀ v : Fin k, ψ.comp (rowEmb (K := K) (σ := fun _ => σ) v).toRingHom = ψ₀)
    (r m q : ℕ)
    (hmu : ∀ i, 1 ≤ i → i ≤ r → (m * i : ℕ∞) ≤ q * idealOrder ψ₀ (obstruction φ A i)) :
    (m * r : ℕ∞) ≤ q * idealOrder ψ (obstruction (multiCode (fun _ : Fin k => φ))
      (piProd (fun _ : Fin k => A)) r) := by
  classical
  rw [obstruction_multi]
  set e : ℕ → ℕ∞ := fun i => idealOrder ψ₀ (obstruction φ A i) with he
  -- every term has order `Σ_v e_{f v}`
  have hterm : ∀ f : Fin k → ℕ, idealOrder ψ (∏ v, Ideal.map (rowEmb (K := K)
      (σ := fun _ => σ) v) (obstruction φ A (f v))) = ∑ v, e (f v) := by
    intro f
    rw [idealOrder_prod]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show Ideal.map (rowEmb (K := K) (σ := fun _ => σ) v) (obstruction φ A (f v)) =
      Ideal.map (rowEmb (K := K) (σ := fun _ => σ) v).toRingHom (obstruction φ A (f v)) from rfl,
      idealOrder_map, hψ v]
  have he0 : e 0 = 0 := by
    simp only [he, obstruction_zero]
    exact le_antisymm (by
      have := idealOrder_le ψ₀ (Submodule.mem_top (x := (1 : MvPolynomial σ K)))
      simpa using this) bot_le
  -- each term: `m r ≤ q · order`
  have hsum : ∀ f : Fin k → ℕ, ∑ v, f v = r → (m * r : ℕ∞) ≤ q * ∑ v, e (f v) := by
    intro f hf
    rw [← hf, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rcases Nat.eq_zero_or_pos (f v) with h0 | hpos
    · simp [h0]
    · have hle : f v ≤ r := hf ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      exact hmu (f v) hpos hle
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr]
    · have := hmu r hr le_rfl
      simpa using this
  · -- the threshold `t = ⌈m r / q⌉`
    set t := (m * r + (q - 1)) / q with ht
    have hdm := Nat.div_add_mod (m * r + (q - 1)) q
    have hmod := Nat.mod_lt (m * r + (q - 1)) hq
    have htA : m * r ≤ q * t := by rw [ht]; omega
    have htB : ∀ n : ℕ, m * r ≤ q * n → t ≤ n := by
      intro n hn
      have : t < n + 1 := by
        rw [ht, Nat.div_lt_iff_lt_mul hq]
        have : (n + 1) * q = q * n + q := by ring
        omega
      omega
    have hT : (t : ℕ∞) ≤ idealOrder ψ (multiConv (fun v => obstruction ((fun _ : Fin k => φ) v)
        ((fun _ : Fin k => A) v)) r) := by
      refine idealOrder_iSup_ge ψ _ _ fun f => idealOrder_iSup_ge ψ _ _ fun hf => ?_
      rw [hterm f]
      have h1 := hsum f hf
      generalize (∑ v, e (f v)) = x at h1 ⊢
      induction x using ENat.recTopCoe with
      | top => exact le_top
      | coe n =>
        have : m * r ≤ q * n := by exact_mod_cast h1
        exact_mod_cast htB n this
    calc (m * r : ℕ∞) = ((m * r : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ ((q * t : ℕ) : ℕ∞) := by exact_mod_cast htA
      _ = q * (t : ℕ∞) := by push_cast; ring
      _ ≤ _ := by gcongr

end NoAmplification

end Nightfall.Calculus
