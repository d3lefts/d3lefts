import Nightfall.DiffPow

/-!
# The Calculus of Structure, Theorem 12.3, without extra hypotheses

For block products of affine-linear codes over a field of characteristic zero, with
`A ⊆ K^p`, `B ⊆ K^q` nonempty and `I(A), I(B) ≠ 0`:

  `J_r(A × B) = Σ_{i+j=r} S_i(A) S_j(B)`  iff  `J_i(A) = S_i(A)` and `J_j(B) = S_j(B)` for all
  `i, j ≤ r`,

with `S` the differential powers (`diffPow`). Zariski–Nagata identifies `S_i` with the
symbolic powers `I(A)^(i)`; that identification is cited, not formalized.
-/

open MvPolynomial Nightfall.Recoverability Nightfall.Composition

set_option linter.deprecated false

namespace Nightfall.Calculus

variable {K : Type*} [Field K]

section Swap

variable {σ τ : Type*}

theorem rename_swap_inl :
    (rename (R := K) (Sum.swap : σ ⊕ τ → τ ⊕ σ)).comp (rename (R := K) Sum.inl) =
      rename (R := K) (Sum.inr : σ → τ ⊕ σ) := by
  apply MvPolynomial.algHom_ext; intro i; simp

theorem rename_swap_inr :
    (rename (R := K) (Sum.swap : σ ⊕ τ → τ ⊕ σ)).comp (rename (R := K) Sum.inr) =
      rename (R := K) (Sum.inl : τ → τ ⊕ σ) := by
  apply MvPolynomial.algHom_ext; intro i; simp

theorem map_swap_inl (I : Ideal (MvPolynomial σ K)) :
    Ideal.map (rename (R := K) (Sum.swap : σ ⊕ τ → τ ⊕ σ)) (Ideal.map (rename (R := K) Sum.inl) I) =
      Ideal.map (rename (R := K) (Sum.inr : σ → τ ⊕ σ)) I := by
  classical
  rw [map_map_algHom, rename_swap_inl]

theorem map_swap_inr (I : Ideal (MvPolynomial τ K)) :
    Ideal.map (rename (R := K) (Sum.swap : σ ⊕ τ → τ ⊕ σ)) (Ideal.map (rename (R := K) Sum.inr) I) =
      Ideal.map (rename (R := K) (Sum.inl : τ → τ ⊕ σ)) I := by
  classical
  rw [map_map_algHom, rename_swap_inr]

/-- Swapping the two blocks of variables exchanges the factors of a composite. -/
theorem conv_swap (U : ℕ → Ideal (MvPolynomial σ K)) (V : ℕ → Ideal (MvPolynomial τ K))
    (r : ℕ) : Ideal.map (rename (R := K) (Sum.swap : σ ⊕ τ → τ ⊕ σ)) (conv U V r) =
      conv V U r := by
  unfold conv
  rw [Ideal.map_iSup]
  simp_rw [Ideal.map_iSup]
  simp_rw [Ideal.map_mul, map_swap_inl, map_swap_inr]
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have e : r - (r - i) = i := by omega
    have h := le_biSup (fun j => Ideal.map (rename (R := K) (Sum.inl : τ → τ ⊕ σ)) (V j) *
      Ideal.map (rename (R := K) (Sum.inr : σ → τ ⊕ σ)) (U (r - j)))
      (Finset.mem_range.mpr (show r - i < r + 1 by omega))
    simp only [e] at h
    rw [mul_comm]
    exact h
  · refine iSup₂_le fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have e : r - (r - j) = j := by omega
    have h := le_biSup (fun i => Ideal.map (rename (R := K) (Sum.inr : σ → τ ⊕ σ)) (U i) *
      Ideal.map (rename (R := K) (Sum.inl : τ → τ ⊕ σ)) (V (r - i)))
      (Finset.mem_range.mpr (show r - j < r + 1 by omega))
    simp only [e] at h
    rw [mul_comm]
    exact h

theorem conv_swap_le {U U' : ℕ → Ideal (MvPolynomial σ K)} {V V' : ℕ → Ideal (MvPolynomial τ K)}
    {r : ℕ} (h : conv U V r ≤ conv U' V' r) : conv V U r ≤ conv V' U' r := by
  rw [← conv_swap U V r, ← conv_swap U' V' r]
  exact Ideal.map_mono h

/-- Theorem 12.3, (a) ⇒ (b), right factor. -/
theorem right_le_of_conv_le (JA SA : ℕ → Ideal (MvPolynomial σ K))
    (JB SB : ℕ → Ideal (MvPolynomial τ K)) (hJB : Antitone JB) (hSA : Antitone SA)
    (hJA : ∀ i, JA i ≤ SA i) (r j₀ : ℕ) (hj₀ : j₀ ≤ r)
    (hstrict : ∃ v ∈ SA (r - j₀), v ∉ SA (r - j₀ + 1))
    (hconv : conv SA SB r ≤ conv JA JB r) : SB j₀ ≤ JB j₀ :=
  left_le_of_conv_le JB SB JA SA hJB hSA hJA r j₀ hj₀ hstrict (conv_swap_le hconv)

end Swap

variable [CharZero K] [DecidableEq K] {ι κ : Type*} [Fintype ι] [Fintype κ] {p q : ℕ}

/-- **Theorem 12.3 (composition commutes with saturation exactly when the factors do).**
For affine-linear codes `Φ`, `Ψ` over a field of characteristic zero and sets
`A ⊆ K^p`, `B ⊆ K^q`, nonempty with nonzero vanishing ideals, and every `r`:
`J_r(A × B; Φ ⊕ Ψ) = Σ_{i+j=r} S_i(A) S_j(B)` iff `J_i(A) = S_i(A)` and `J_j(B) = S_j(B)`
for all `i, j ≤ r`. -/
theorem saturation_iff (φ : ι → MvPolynomial (Fin p) K) (ψ : κ → MvPolynomial (Fin q) K)
    (hφ : IsAffineCode φ) (hψ : IsAffineCode ψ) (A : Set (Fin p → K)) (B : Set (Fin q → K))
    (hA : A.Nonempty) (hB : B.Nonempty) (hIA : vanishingIdeal A ≠ ⊥)
    (hIB : vanishingIdeal B ≠ ⊥) (r : ℕ) :
    obstruction (blockCode φ ψ) (prodSet A B) r = conv (diffPow A) (diffPow B) r ↔
      (∀ i ≤ r, obstruction φ A i = diffPow A i) ∧
        (∀ j ≤ r, obstruction ψ B j = diffPow B j) := by
  have hb : obstruction (blockCode φ ψ) (prodSet A B) r =
      conv (obstruction φ A) (obstruction ψ B) r := by
    rw [obstruction_block]; rfl
  rw [hb]
  constructor
  · intro h
    refine ⟨fun i hi => le_antisymm (obstruction_le_diffPow φ hφ A i) ?_,
      fun j hj => le_antisymm (obstruction_le_diffPow ψ hψ B j) ?_⟩
    · exact left_le_of_conv_le (obstruction φ A) (diffPow A) (obstruction ψ B) (diffPow B)
        (obstruction_antitone φ A) (diffPow_antitone B) (obstruction_le_diffPow ψ hψ B)
        r i hi (diffPow_strict hB hIB (r - i)) h.symm.le
    · exact right_le_of_conv_le (obstruction φ A) (diffPow A) (obstruction ψ B) (diffPow B)
        (obstruction_antitone ψ B) (diffPow_antitone A) (obstruction_le_diffPow φ hφ A)
        r j hj (diffPow_strict hA hIA (r - j)) h.symm.le
  · rintro ⟨h1, h2⟩
    exact conv_eq_of_eq _ _ _ _ r h1 h2

/-- The inclusion half: the composite obstruction ideal always lies in the composite of the
differential powers. -/
theorem obstruction_block_le_conv (φ : ι → MvPolynomial (Fin p) K)
    (ψ : κ → MvPolynomial (Fin q) K) (hφ : IsAffineCode φ) (hψ : IsAffineCode ψ)
    (A : Set (Fin p → K)) (B : Set (Fin q → K)) (r : ℕ) :
    obstruction (blockCode φ ψ) (prodSet A B) r ≤ conv (diffPow A) (diffPow B) r := by
  rw [obstruction_block]
  refine iSup₂_le fun i hi => ?_
  refine le_trans ?_ (le_biSup (fun i => Ideal.map (rename (R := K) Sum.inl) (diffPow A i) *
    Ideal.map (rename (R := K) Sum.inr) (diffPow B (r - i))) hi)
  exact Ideal.mul_mono (Ideal.map_mono (obstruction_le_diffPow φ hφ A i))
    (Ideal.map_mono (obstruction_le_diffPow ψ hψ B (r - i)))

section Reg

variable [Infinite K] [DecidableEq K] {ι κ : Type*} [Fintype ι] [Fintype κ] {p q : ℕ}

/-- **Theorem 5.1 over any infinite field, under (REG) for both factors.** -/
theorem saturation_iff_reg (φ : ι → MvPolynomial (Fin p) K) (ψ : κ → MvPolynomial (Fin q) K)
    (hφ : IsAffineCode φ) (hψ : IsAffineCode ψ) (A : Set (Fin p → K)) (B : Set (Fin q → K))
    (hRA : REGProp A) (hRB : REGProp B) (r : ℕ) :
    obstruction (blockCode φ ψ) (prodSet A B) r = conv (diffPow A) (diffPow B) r ↔
      (∀ i ≤ r, obstruction φ A i = diffPow A i) ∧
        (∀ j ≤ r, obstruction ψ B j = diffPow B j) := by
  have hb : obstruction (blockCode φ ψ) (prodSet A B) r =
      conv (obstruction φ A) (obstruction ψ B) r := by
    rw [obstruction_block]; rfl
  rw [hb]
  constructor
  · intro h
    refine ⟨fun i hi => le_antisymm (obstruction_le_diffPow φ hφ A i) ?_,
      fun j hj => le_antisymm (obstruction_le_diffPow ψ hψ B j) ?_⟩
    · exact left_le_of_conv_le (obstruction φ A) (diffPow A) (obstruction ψ B) (diffPow B)
        (obstruction_antitone φ A) (diffPow_antitone B) (obstruction_le_diffPow ψ hψ B)
        r i hi (diffPow_strict_reg hRB (r - i)) h.symm.le
    · exact right_le_of_conv_le (obstruction φ A) (diffPow A) (obstruction ψ B) (diffPow B)
        (obstruction_antitone ψ B) (diffPow_antitone A) (obstruction_le_diffPow φ hφ A)
        r j hj (diffPow_strict_reg hRA (r - j)) h.symm.le
  · rintro ⟨h1, h2⟩
    exact conv_eq_of_eq _ _ _ _ r h1 h2

end Reg

end Nightfall.Calculus
