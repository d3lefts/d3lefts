import Nightfall.Composition
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The Calculus of Structure, Theorem 12.3: composition commutes with saturation
exactly when the factors do

Consolidated core C6. We prove the theorem for abstract filtrations of ideals:
`J^A_i ⊆ S^A_i`, `J^B_j ⊆ S^B_j`, all four decreasing, `J_0 = S_0 = (1)`, and the
`S`-filtrations strictly decreasing through `r`. In the monograph `J` is the obstruction
filtration and `S` the symbolic powers. There `J ⊆ S` is SEP Theorem A (with
Zariski–Nagata) and strict decrease is Lemma 12.2; both are inputs here.

The composite of two filtrations is `conv U V r = Σ_{i+j=r} U_i V_j` in `K[σ ⊕ τ]`, the
right side of `Nightfall.Composition.obstruction_block`.
-/

open MvPolynomial

set_option linter.deprecated false

namespace Nightfall.Calculus

variable {K σ τ : Type*} [Field K]

/-- `Σ_{i+j=r} U_i V_j` in `K[σ ⊕ τ]`. -/
noncomputable def conv (U : ℕ → Ideal (MvPolynomial σ K)) (V : ℕ → Ideal (MvPolynomial τ K))
    (r : ℕ) : Ideal (MvPolynomial (σ ⊕ τ) K) :=
  ⨆ i ∈ Finset.range (r + 1),
    Ideal.map (rename Sum.inl) (U i) * Ideal.map (rename Sum.inr) (V (r - i))

/-! ## Applying a functional to the right-hand variables -/

/-- `id ⊗ φ`: apply a linear functional to every coefficient (a polynomial in the
right-hand variables). -/
noncomputable def coeffApply (φ : MvPolynomial τ K →ₗ[K] K)
    (Q : MvPolynomial σ (MvPolynomial τ K)) : MvPolynomial σ K :=
  ∑ m ∈ Q.support, monomial m (φ (Q.coeff m))

theorem coeff_coeffApply (φ : MvPolynomial τ K →ₗ[K] K)
    (Q : MvPolynomial σ (MvPolynomial τ K)) (m : σ →₀ ℕ) :
    (coeffApply φ Q).coeff m = φ (Q.coeff m) := by
  classical
  unfold coeffApply
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : m ∈ Q.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · rw [notMem_support_iff.mp hm, map_zero]
    · intro b hb
      have : b ≠ m := fun e => hm (e ▸ hb)
      simp [this]

theorem coeffApply_add (φ : MvPolynomial τ K →ₗ[K] K) (P Q : MvPolynomial σ (MvPolynomial τ K)) :
    coeffApply φ (P + Q) = coeffApply φ P + coeffApply φ Q := by
  ext m; simp [coeff_coeffApply]

theorem coeffApply_zero (φ : MvPolynomial τ K →ₗ[K] K) :
    coeffApply φ (0 : MvPolynomial σ (MvPolynomial τ K)) = 0 := by
  ext m; simp [coeff_coeffApply]

/-- `(id ⊗ φ)(c · x) = (id ⊗ φ)(c) · x` for `x` with scalar coefficients. -/
theorem coeffApply_mul_mapC (φ : MvPolynomial τ K →ₗ[K] K)
    (c : MvPolynomial σ (MvPolynomial τ K)) (x : MvPolynomial σ K) :
    coeffApply φ (c * MvPolynomial.map (C : K →+* MvPolynomial τ K) x) = coeffApply φ c * x := by
  classical
  ext m
  rw [coeff_coeffApply, coeff_mul, coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro ab _
  rw [coeff_map, coeff_coeffApply, mul_comm (c.coeff ab.1), C_mul', map_smul, smul_eq_mul,
    mul_comm]

theorem coeffApply_eq_zero (φ : MvPolynomial τ K →ₗ[K] K) {Q : MvPolynomial σ (MvPolynomial τ K)}
    (h : ∀ m, φ (Q.coeff m) = 0) : coeffApply φ Q = 0 := by
  ext m; rw [coeff_coeffApply, h]; simp

theorem coeffApply_mem_of_mem_map (φ : MvPolynomial τ K →ₗ[K] K) {J : Ideal (MvPolynomial σ K)}
    {Q : MvPolynomial σ (MvPolynomial τ K)}
    (hQ : Q ∈ Ideal.map (MvPolynomial.map (C : K →+* MvPolynomial τ K)) J) :
    coeffApply φ Q ∈ J := by
  suffices h : ∀ c, coeffApply φ (c * Q) ∈ J by simpa using h 1
  refine Submodule.span_induction (p := fun Q _ => ∀ c, coeffApply φ (c * Q) ∈ J) ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨x, hx, rfl⟩ c
    rw [coeffApply_mul_mapC]
    exact J.mul_mem_left _ hx
  · intro c; rw [mul_zero, coeffApply_zero]; exact J.zero_mem
  · intro x y _ _ hx hy c
    rw [mul_add, coeffApply_add]; exact J.add_mem (hx c) (hy c)
  · intro a x _ hx c
    rw [smul_eq_mul, ← mul_assoc]; exact hx (c * a)

/-! ## The two block embeddings in iterated form -/

theorem sumToIter_rename_inl (a : MvPolynomial σ K) :
    sumToIter K σ τ (rename Sum.inl a) = MvPolynomial.map (C : K →+* MvPolynomial τ K) a := by
  have : (sumToIter K σ τ).comp (rename (R := K) (Sum.inl : σ → σ ⊕ τ)).toRingHom =
      MvPolynomial.map (C : K →+* MvPolynomial τ K) := by
    apply MvPolynomial.ringHom_ext
    · intro k; simp [sumToIter_C]
    · intro i; simp [sumToIter_Xl]
  exact congrArg (fun f => f a) this

theorem sumToIter_rename_inr (b : MvPolynomial τ K) :
    sumToIter K σ τ (rename Sum.inr b) = C b := by
  have : (sumToIter K σ τ).comp (rename (R := K) (Sum.inr : τ → σ ⊕ τ)).toRingHom = C := by
    apply MvPolynomial.ringHom_ext
    · intro k; simp [sumToIter_C]
    · intro j; simp [sumToIter_Xr]
  exact congrArg (fun f => f b) this

theorem sumToIter_mem_left {J : Ideal (MvPolynomial σ K)} {f : MvPolynomial (σ ⊕ τ) K}
    (hf : f ∈ Ideal.map (rename Sum.inl) J) :
    sumToIter K σ τ f ∈ Ideal.map (MvPolynomial.map (C : K →+* MvPolynomial τ K)) J := by
  have hle : Ideal.map (rename Sum.inl) J ≤
      Ideal.comap (sumToIter K σ τ) (Ideal.map (MvPolynomial.map (C : K →+* MvPolynomial τ K)) J) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_comap]
    erw [sumToIter_rename_inl]
    exact Ideal.mem_map_of_mem _ hx
  exact hle hf

theorem sumToIter_coeff_mem_right {J : Ideal (MvPolynomial τ K)} {f : MvPolynomial (σ ⊕ τ) K}
    (hf : f ∈ Ideal.map (rename Sum.inr) J) (m : σ →₀ ℕ) :
    (sumToIter K σ τ f).coeff m ∈ J := by
  have hle : Ideal.map (rename Sum.inr) J ≤
      Ideal.comap (sumToIter K σ τ) (Ideal.map (C : MvPolynomial τ K →+* MvPolynomial σ (MvPolynomial τ K)) J) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_comap]
    erw [sumToIter_rename_inr]
    exact Ideal.mem_map_of_mem _ hx
  exact (MvPolynomial.mem_map_C_iff.mp (hle hf)) m

theorem exists_functional {I : Ideal (MvPolynomial τ K)} {v : MvPolynomial τ K} (hv : v ∉ I) :
    ∃ φ : MvPolynomial τ K →ₗ[K] K, φ v = 1 ∧ ∀ y ∈ I, φ y = 0 := by
  obtain ⟨f, hfv, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := I.restrictScalars K) (x := v) hv (Module.Projective.of_free)
  refine ⟨(f v)⁻¹ • f, by simp [hfv], fun y hy => ?_⟩
  have : f y ∈ Submodule.map f (I.restrictScalars K) := Submodule.mem_map_of_mem hy
  rw [hfp, Submodule.mem_bot] at this
  simp [this]

/-- `id ⊗ φ` on `K[σ ⊕ τ]`. -/
noncomputable def sideApply (φ : MvPolynomial τ K →ₗ[K] K) (g : MvPolynomial (σ ⊕ τ) K) :
    MvPolynomial σ K := coeffApply φ (sumToIter K σ τ g)

theorem sideApply_add (φ : MvPolynomial τ K →ₗ[K] K) (g h : MvPolynomial (σ ⊕ τ) K) :
    sideApply φ (g + h) = sideApply φ g + sideApply φ h := by
  unfold sideApply; rw [map_add, coeffApply_add]

theorem sideApply_zero (φ : MvPolynomial τ K →ₗ[K] K) :
    sideApply (σ := σ) φ 0 = 0 := by
  unfold sideApply; rw [map_zero, coeffApply_zero]

theorem sideApply_block (φ : MvPolynomial τ K →ₗ[K] K) (x : MvPolynomial σ K)
    (v : MvPolynomial τ K) : sideApply φ (rename Sum.inl x * rename Sum.inr v) = φ v • x := by
  classical
  unfold sideApply
  rw [map_mul, sumToIter_rename_inl, sumToIter_rename_inr, mul_comm, coeffApply_mul_mapC]
  have : coeffApply φ (C v : MvPolynomial σ (MvPolynomial τ K)) = C (φ v) := by
    ext m
    rw [coeff_coeffApply, coeff_C, coeff_C]
    split_ifs <;> simp
  rw [this, C_mul']

/-! ## Theorem 12.3, the left factor -/

/-- If the `S`-composite lies in the `J`-composite, then `S^A_{i₀} ⊆ J^A_{i₀}`, provided
`S^B_{r-i₀} ⊋ S^B_{r-i₀+1}`. -/
theorem left_le_of_conv_le (JA SA : ℕ → Ideal (MvPolynomial σ K))
    (JB SB : ℕ → Ideal (MvPolynomial τ K)) (hJA : Antitone JA) (hSB : Antitone SB)
    (hJB : ∀ j, JB j ≤ SB j) (r i₀ : ℕ) (hi₀ : i₀ ≤ r)
    (hstrict : ∃ v ∈ SB (r - i₀), v ∉ SB (r - i₀ + 1))
    (hconv : conv SA SB r ≤ conv JA JB r) : SA i₀ ≤ JA i₀ := by
  obtain ⟨v, hv, hvn⟩ := hstrict
  obtain ⟨φ, hφv, hφker⟩ := exists_functional hvn
  have hterm : ∀ i ∈ Finset.range (r + 1), ∀ g ∈ Ideal.map (rename (R := K) (Sum.inl : σ → σ ⊕ τ)) (JA i) *
      Ideal.map (rename (R := K) (Sum.inr : τ → σ ⊕ τ)) (JB (r - i)),
      sideApply φ g ∈ JA i₀ := by
    intro i hi g hg
    by_cases hii : i₀ ≤ i
    · have h1 : g ∈ Ideal.map (rename (R := K) (Sum.inl : σ → σ ⊕ τ)) (JA i) :=
        Ideal.mul_le_left hg
      have h2 := sumToIter_mem_left (τ := τ) h1
      have h3 : coeffApply φ (sumToIter K σ τ g) ∈ JA i := coeffApply_mem_of_mem_map φ h2
      unfold sideApply
      exact hJA hii h3
    · have hr : r - i₀ + 1 ≤ r - i := by
        have := Finset.mem_range.mp hi; omega
      have hzero : sideApply φ g = 0 := by
        unfold sideApply
        apply coeffApply_eq_zero
        intro m
        have h1 : g ∈ Ideal.map (rename (R := K) (Sum.inr : τ → σ ⊕ τ)) (JB (r - i)) :=
          Ideal.mul_le_right hg
        exact hφker _ (hSB hr (hJB _ (sumToIter_coeff_mem_right h1 m)))
      rw [hzero]; exact (JA i₀).zero_mem
  have hLJ : ∀ g ∈ conv JA JB r, sideApply φ g ∈ JA i₀ := by
    intro g hg
    unfold conv at hg
    refine Submodule.iSup_induction _ (motive := fun g => sideApply φ g ∈ JA i₀) hg ?_ ?_ ?_
    · intro i g hg'
      refine Submodule.iSup_induction _ (motive := fun g => sideApply φ g ∈ JA i₀) hg' ?_ ?_ ?_
      · intro hi g hgi
        exact hterm i hi g hgi
      · rw [sideApply_zero]; exact (JA i₀).zero_mem
      · intro x y hx hy; rw [sideApply_add]; exact (JA i₀).add_mem hx hy
    · rw [sideApply_zero]; exact (JA i₀).zero_mem
    · intro x y hx hy; rw [sideApply_add]; exact (JA i₀).add_mem hx hy
  intro x hx
  have hxv : rename Sum.inl x * rename Sum.inr v ∈ conv SA SB r := by
    unfold conv
    have hmem : rename Sum.inl x * rename Sum.inr v ∈
        Ideal.map (rename Sum.inl) (SA i₀) * Ideal.map (rename (R := K) (Sum.inr : τ → σ ⊕ τ)) (SB (r - i₀)) :=
      Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hx) (Ideal.mem_map_of_mem _ hv)
    exact (le_biSup (fun i => Ideal.map (rename (R := K) (Sum.inl : σ → σ ⊕ τ)) (SA i) *
      Ideal.map (rename (R := K) (Sum.inr : τ → σ ⊕ τ)) (SB (r - i)))
      (Finset.mem_range.mpr (by omega))) hmem
  have h := hLJ _ (hconv hxv)
  rwa [sideApply_block, hφv, one_smul] at h


/-- Converse direction of Theorem 12.3: if both factors are saturated through `r`, so is the
composite filtration. -/
theorem conv_eq_of_eq (JA SA : ℕ → Ideal (MvPolynomial σ K)) (JB SB : ℕ → Ideal (MvPolynomial τ K))
    (r : ℕ) (hA : ∀ i ≤ r, SA i = JA i) (hB : ∀ j ≤ r, SB j = JB j) :
    conv SA SB r = conv JA JB r := by
  unfold conv
  refine iSup_congr fun i => iSup_congr fun hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [hA i (by omega), hB (r - i) (by omega)]

/-! ## The theorem for the obstruction filtration of a product -/

section Obstruction

open Nightfall.Composition Nightfall.Recoverability

variable {ι κ σ' τ' : Type*} [Fintype ι] [Fintype κ] [DecidableEq K]

theorem obstruction_antitone (φ : ι → MvPolynomial σ' K) (A : Set (σ' → K)) :
    Antitone (obstruction φ A) := by
  intro i j hij
  exact Ideal.map_mono (vanishingIdeal_antitone (editChain_mono _ hij))

/-- Theorem 12.3, (a) ⇒ (b), left factor, for obstruction filtrations: if a filtration `S`
on the composite (`Σ S^A_i S^B_j`) lies in the obstruction ideal `J_r(A × B)`, the
right `S`-filtration contains the right obstructions and drops strictly at `r - i₀`, then
`S^A_{i₀} ⊆ J_{i₀}(A)`. -/
theorem saturation_left (φ : ι → MvPolynomial σ' K) (ψ : κ → MvPolynomial τ' K)
    (A : Set (σ' → K)) (B : Set (τ' → K)) (SA : ℕ → Ideal (MvPolynomial σ' K))
    (SB : ℕ → Ideal (MvPolynomial τ' K)) (hSB : Antitone SB)
    (hJB : ∀ j, obstruction ψ B j ≤ SB j) (r i₀ : ℕ) (hi₀ : i₀ ≤ r)
    (hstrict : ∃ v ∈ SB (r - i₀), v ∉ SB (r - i₀ + 1))
    (hsat : conv SA SB r ≤ obstruction (blockCode φ ψ) (prodSet A B) r) :
    SA i₀ ≤ obstruction φ A i₀ := by
  rw [obstruction_block] at hsat
  exact left_le_of_conv_le (obstruction φ A) SA (obstruction ψ B) SB
    (obstruction_antitone φ A) hSB hJB r i₀ hi₀ hstrict hsat

end Obstruction

end Nightfall.Calculus
