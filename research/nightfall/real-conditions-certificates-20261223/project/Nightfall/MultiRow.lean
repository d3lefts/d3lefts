import Nightfall.BlockPacking

/-!
# Several factors (v3 Corollary 4.8)

Rows `k : Fin n`, row `k` with parameters `σ k`, code coordinates `ι k`, code `φ k` and set
`A k`. The multi-row block code reads row `k` with `φ k`, and the product set is `piProd A`.

* `obstruction_reindex`: obstruction filtrations are invariant under renaming parameter and code
  coordinates.
* `obstruction_multi` (**Corollary 4.8**): over any field,
  `J_r(∏ A_k) = Σ_{Σ_k i_k = r} ∏_k J_{i_k}(A_k)`, by induction from the composition law
  (`obstruction_block`).
-/

open MvPolynomial Nightfall.Recoverability Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.Calculus

variable {K : Type} [Field K] [DecidableEq K]

/-! ## Reindexing -/

section Reindex

variable {α α' β β' : Type}

theorem image_comp_mem (e : β ≃ β') (S : Set (β → K)) (z : β' → K) :
    z ∈ (fun x => x ∘ e.symm) '' S ↔ z ∘ e ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : (x ∘ e.symm) ∘ e = x := by funext i; simp
    rw [this]; exact hx
  · intro hz
    refine ⟨z ∘ e, hz, ?_⟩
    funext i; simp

variable [Fintype β] [Fintype β']

theorem hamming_comp (e : β ≃ β') (x y : β' → K) :
    hamming (x ∘ e) (y ∘ e) = hamming x y := by
  unfold hamming
  exact Fintype.sum_equiv e _ _ (fun i => rfl)

theorem editChain_comp (e : β ≃ β') (Y : Set (β → K)) (r : ℕ) :
    editChain ((fun x => x ∘ e.symm) '' Y) r = (fun x => x ∘ e.symm) '' editChain Y r := by
  ext z
  rw [image_comp_mem]
  cases r with
  | zero => simp [editChain]
  | succ s =>
    simp only [editChain, editNbhd, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, hy, hd⟩
      rw [image_comp_mem] at hy
      refine ⟨y ∘ e, hy, ?_⟩
      rwa [hamming_comp]
    · rintro ⟨y, hy, hd⟩
      refine ⟨y ∘ e.symm, (image_comp_mem e Y _).mpr (by
        have : (y ∘ e.symm) ∘ e = y := by funext i; simp
        rwa [this]), ?_⟩
      have := hamming_comp e z (y ∘ e.symm)
      have h2 : (y ∘ e.symm) ∘ e = y := by funext i; simp
      rw [h2] at this
      omega

theorem vanishingIdeal_comp (e : β ≃ β') (Z : Set (β → K)) :
    vanishingIdeal ((fun x => x ∘ e.symm) '' Z) = Ideal.map (rename (R := K) e) (vanishingIdeal Z) := by
  have hcomap : Ideal.map (rename (R := K) e) (vanishingIdeal Z) =
      Ideal.comap (rename (R := K) e.symm) (vanishingIdeal Z) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro F hF
      rw [Ideal.mem_comap, Ideal.mem_comap, rename_rename]
      simpa using hF
    · intro F hF
      rw [Ideal.mem_comap] at hF
      have : F = rename e (rename e.symm F) := by rw [rename_rename]; simp
      rw [this]
      exact Ideal.mem_map_of_mem _ hF
  rw [hcomap]
  ext F
  rw [Ideal.mem_comap, mem_vanishingIdeal, mem_vanishingIdeal]
  constructor
  · intro h z hz
    have := h (z ∘ e.symm) ⟨z, hz, rfl⟩
    rw [eval_rename]; exact this
  · rintro h _ ⟨z, hz, rfl⟩
    have := h z hz
    rw [eval_rename] at this
    exact this

/-- Renamed code: `φ' j = rename eP (φ (eC.symm j))`. -/
noncomputable def renameCode (eP : α ≃ α') (eC : β ≃ β') (φ : β → MvPolynomial α K) :
    β' → MvPolynomial α' K := fun j => rename eP (φ (eC.symm j))

theorem encode_renameCode (eP : α ≃ α') (eC : β ≃ β') (φ : β → MvPolynomial α K) (A : Set (α → K)) :
    encode (renameCode eP eC φ) '' ((fun a => a ∘ eP.symm) '' A) =
      (fun z => z ∘ eC.symm) '' (encode φ '' A) := by
  rw [Set.image_image, Set.image_image]
  refine Set.image_congr fun a _ => ?_
  funext j
  simp [encode, renameCode, eval_rename, Function.comp_def]

theorem aeval_renameCode_comp (eP : α ≃ α') (eC : β ≃ β') (φ : β → MvPolynomial α K) :
    (aeval (renameCode eP eC φ)).comp (rename (R := K) eC) = (rename eP).comp (aeval φ) := by
  apply MvPolynomial.algHom_ext; intro j; simp [renameCode]

/-- Obstruction filtrations are invariant under renaming coordinates. -/
theorem obstruction_reindex (eP : α ≃ α') (eC : β ≃ β') (φ : β → MvPolynomial α K)
    (A : Set (α → K)) (r : ℕ) :
    obstruction (renameCode eP eC φ) ((fun a => a ∘ eP.symm) '' A) r =
      Ideal.map (rename (R := K) eP) (obstruction φ A r) := by
  rw [obstruction, encode_renameCode, editChain_comp, vanishingIdeal_comp, obstruction,
    map_map_algHom, map_map_algHom, aeval_renameCode_comp]

end Reindex

/-! ## Several factors -/

section Multi

/-- `Σ k : Fin (n+1), σ k ≃ σ 0 ⊕ Σ k : Fin n, σ k.succ`. -/
def sigmaSucc {n : ℕ} (σ : Fin (n + 1) → Type) : (Σ k, σ k) ≃ σ 0 ⊕ Σ k : Fin n, σ k.succ where
  toFun x := Fin.cases (motive := fun k => σ k → σ 0 ⊕ Σ k : Fin n, σ k.succ)
    (fun y => Sum.inl y) (fun k y => Sum.inr ⟨k, y⟩) x.1 x.2
  invFun := Sum.elim (fun y => ⟨0, y⟩) (fun y => ⟨y.1.succ, y.2⟩)
  left_inv := by
    rintro ⟨k, y⟩
    cases k using Fin.cases <;> simp
  right_inv := by
    rintro (y | ⟨k, y⟩) <;> simp

@[simp] theorem sigmaSucc_zero {n : ℕ} (σ : Fin (n + 1) → Type) (y : σ 0) :
    sigmaSucc σ ⟨0, y⟩ = Sum.inl y := rfl

@[simp] theorem sigmaSucc_succ {n : ℕ} (σ : Fin (n + 1) → Type) (k : Fin n) (y : σ k.succ) :
    sigmaSucc σ ⟨k.succ, y⟩ = Sum.inr ⟨k, y⟩ := rfl

variable {n : ℕ}

/-- Embedding of row `k`'s polynomials. -/
noncomputable def rowEmb {σ : Fin n → Type} (k : Fin n) :
    MvPolynomial (σ k) K →ₐ[K] MvPolynomial (Σ k, σ k) K := rename (Sigma.mk k)

/-- The product of the row sets. -/
def piProd {σ : Fin n → Type} (A : ∀ k, Set (σ k → K)) : Set ((Σ k, σ k) → K) :=
  {a | ∀ k, (fun y => a ⟨k, y⟩) ∈ A k}

/-- The multi-row block code. -/
noncomputable def multiCode {σ ι : Fin n → Type} (φ : ∀ k, ι k → MvPolynomial (σ k) K) :
    (Σ k, ι k) → MvPolynomial (Σ k, σ k) K := fun x => rowEmb x.1 (φ x.1 x.2)

/-- The right side of Corollary 4.8. -/
noncomputable def multiConv {σ : Fin n → Type} (U : ∀ k, ℕ → Ideal (MvPolynomial (σ k) K))
    (r : ℕ) : Ideal (MvPolynomial (Σ k, σ k) K) :=
  ⨆ (f : Fin n → ℕ) (_ : ∑ k, f k = r), ∏ k, Ideal.map (rowEmb k) (U k (f k))

theorem piProd_succ {σ : Fin (n + 1) → Type} (A : ∀ k, Set (σ k → K)) :
    (fun a => a ∘ (sigmaSucc σ).symm) '' piProd A =
      prodSet (A 0) (piProd (fun k : Fin n => A k.succ)) := by
  ext a
  rw [image_comp_mem]
  simp only [piProd, prodSet, Set.mem_setOf_eq]
  constructor
  · intro h
    exact ⟨h 0, fun k => h k.succ⟩
  · rintro ⟨h0, hs⟩ k
    cases k using Fin.cases with
    | zero => exact h0
    | succ k => exact hs k

theorem multiCode_succ {σ ι : Fin (n + 1) → Type} [∀ k, Fintype (ι k)]
    (φ : ∀ k, ι k → MvPolynomial (σ k) K) :
    renameCode (sigmaSucc σ) (sigmaSucc ι) (multiCode φ) =
      blockCode (φ 0) (multiCode (fun k : Fin n => φ k.succ)) := by
  funext j
  rcases j with y | ⟨k, y⟩
  · simp only [renameCode, blockCode, Sum.elim_inl, multiCode, rowEmb]
    rw [show (sigmaSucc ι).symm (Sum.inl y) = ⟨0, y⟩ from rfl, rename_rename]
    rfl
  · simp only [renameCode, blockCode, Sum.elim_inr, multiCode, rowEmb]
    rw [show (sigmaSucc ι).symm (Sum.inr ⟨k, y⟩) = ⟨k.succ, y⟩ from rfl, rename_rename,
      rename_rename]
    rfl

theorem map_finset_prod {ι R S : Type*} [CommSemiring R] [CommSemiring S] (g : R →+* S)
    (s : Finset ι) (I : ι → Ideal R) :
    Ideal.map g (∏ k ∈ s, I k) = ∏ k ∈ s, Ideal.map g (I k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.map_top]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul, ih]

theorem map_multiConv {σ : Fin n → Type} {τ : Type} (g : MvPolynomial (Σ k, σ k) K →ₐ[K]
    MvPolynomial τ K) (U : ∀ k, ℕ → Ideal (MvPolynomial (σ k) K)) (r : ℕ) :
    Ideal.map g (multiConv U r) =
      ⨆ (f : Fin n → ℕ) (_ : ∑ k, f k = r), ∏ k, Ideal.map (g.comp (rowEmb k)) (U k (f k)) := by
  rw [multiConv, Ideal.map_iSup]
  refine iSup_congr fun f => ?_
  rw [Ideal.map_iSup]
  refine iSup_congr fun _ => ?_
  rw [show (Ideal.map g (∏ k, Ideal.map (rowEmb k) (U k (f k)))) =
      ∏ k, Ideal.map g.toRingHom (Ideal.map (rowEmb k) (U k (f k))) from
    map_finset_prod g.toRingHom _ _]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact map_map_algHom _ _ _

/-- **Corollary 4.8 (several factors).** Over any field and for any row sets,
`J_r(∏_k A_k) = Σ_{Σ i_k = r} ∏_k J_{i_k}(A_k)`. -/
theorem obstruction_multi : ∀ (n : ℕ) {σ ι : Fin n → Type} [∀ k, Fintype (ι k)]
    (φ : ∀ k, ι k → MvPolynomial (σ k) K) (A : ∀ k, Set (σ k → K)) (r : ℕ),
    obstruction (multiCode φ) (piProd A) r = multiConv (fun k => obstruction (φ k) (A k)) r
  | 0, σ, ι, _, φ, A, r => by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [obstruction_zero]
      refine le_antisymm ?_ le_top
      refine le_trans ?_ (le_iSup₂ (f := fun (f : Fin 0 → ℕ) (_ : ∑ k, f k = 0) =>
        ∏ k, Ideal.map (rowEmb k) (obstruction (φ k) (A k) (f k))) (fun k => k.elim0) (by simp))
      simp
    · have hbot : multiConv (fun k => obstruction (φ k) (A k)) r = ⊥ := by
        rw [multiConv, eq_bot_iff]
        refine iSup₂_le fun f hf => ?_
        simp at hf; omega
      rw [hbot, eq_bot_iff]
      intro F hF
      rw [Ideal.mem_bot]
      -- everything lives in a ring with no variables
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have hpt : ∀ z : (Σ k : Fin 0, ι k) → K, z ∈ editChain (encode (multiCode φ) '' piProd A) (s + 1) := by
        intro z
        refine ⟨encode (multiCode φ) (fun x => x.1.elim0), ⟨_, fun k => k.elim0, rfl⟩, ?_⟩
        simp [hamming]
      have hI : vanishingIdeal (editChain (encode (multiCode φ) '' piProd A) (s + 1)) = ⊥ := by
        rw [eq_bot_iff]
        intro G hG
        rw [mem_vanishingIdeal] at hG
        rw [Ideal.mem_bot, MvPolynomial.eq_C_of_isEmpty G]
        have := hG (fun x => x.1.elim0) (hpt _)
        rw [MvPolynomial.eq_C_of_isEmpty G, eval_C] at this
        rw [this, map_zero]
      rw [obstruction, hI, Ideal.map_bot] at hF
      exact (Ideal.mem_bot.mp hF)
  | n + 1, σ, ι, _, φ, A, r => by
    have hinv : ∀ I : Ideal (MvPolynomial (Σ k, σ k) K),
        I = Ideal.map (rename (R := K) (sigmaSucc σ).symm)
          (Ideal.map (rename (R := K) (sigmaSucc σ)) I) := by
      intro I
      rw [map_map_algHom]
      have : (rename (R := K) (sigmaSucc σ).symm).comp (rename (sigmaSucc σ)) = AlgHom.id K _ := by
        apply MvPolynomial.algHom_ext; intro x; simp
      rw [this]
      exact (Ideal.map_id I).symm
    rw [hinv (obstruction (multiCode φ) (piProd A) r), ← obstruction_reindex (sigmaSucc σ) (sigmaSucc ι),
      multiCode_succ, piProd_succ,
      obstruction_block, Ideal.map_iSup]
    simp_rw [Ideal.map_iSup, Ideal.map_mul, map_map_algHom]
    have IH : ∀ j, obstruction (multiCode fun k : Fin n => φ k.succ) (piProd fun k => A k.succ) j =
        multiConv (fun k => obstruction (φ k.succ) (A k.succ)) j := fun j => by
      convert obstruction_multi n (fun k : Fin n => φ k.succ) (fun k => A k.succ) j
    simp_rw [IH, map_multiConv]
    have e0 : (rename (R := K) (sigmaSucc σ).symm).comp (rename Sum.inl) = rowEmb (σ := σ) 0 := by
      apply MvPolynomial.algHom_ext; intro x; simp [rowEmb]; rfl
    have es : ∀ k : Fin n, ((rename (R := K) (sigmaSucc σ).symm).comp (rename Sum.inr)).comp
        (rowEmb (σ := fun k : Fin n => σ k.succ) k) = rowEmb (σ := σ) k.succ := by
      intro k; apply MvPolynomial.algHom_ext; intro x; simp [rowEmb]; rfl
    simp_rw [e0, es]
    simp_rw [Ideal.mul_iSup]
    rw [multiConv]
    apply le_antisymm
    · refine iSup₂_le fun i hi => iSup₂_le fun f hf => ?_
      have hi' := Finset.mem_range.mp hi
      refine le_trans ?_ (le_iSup₂ (f := fun (g : Fin (n + 1) → ℕ) (_ : ∑ k, g k = r) =>
        ∏ k, Ideal.map (rowEmb k) (obstruction (φ k) (A k) (g k))) (Fin.cons i f) ?_)
      · rw [Fin.prod_univ_succ]; simp
      · rw [Fin.sum_univ_succ]; simp [hf]; omega
    · refine iSup₂_le fun g hg => ?_
      rw [Fin.sum_univ_succ] at hg
      refine le_trans ?_ (le_iSup₂ (f := fun i (_ : i ∈ Finset.range (r + 1)) =>
        ⨆ (f : Fin n → ℕ) (_ : ∑ k, f k = r - i),
          Ideal.map (rowEmb 0) (obstruction (φ 0) (A 0) i) *
            ∏ k : Fin n, Ideal.map (rowEmb k.succ) (obstruction (φ k.succ) (A k.succ) (f k)))
        (g 0) (Finset.mem_range.mpr (by omega)))
      refine le_trans ?_ (le_iSup₂ (f := fun (f : Fin n → ℕ) (_ : ∑ k, f k = r - g 0) =>
          Ideal.map (rowEmb 0) (obstruction (φ 0) (A 0) (g 0)) *
            ∏ k : Fin n, Ideal.map (rowEmb k.succ) (obstruction (φ k.succ) (A k.succ) (f k)))
        (fun k => g k.succ) (by omega))
      rw [Fin.prod_univ_succ]

end Multi

end Nightfall.Calculus
