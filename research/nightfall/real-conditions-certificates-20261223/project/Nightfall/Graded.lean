import Nightfall.GradedAbstract
import Nightfall.Composition
import Nightfall.CompSat
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The Calculus of Structure: Corollary 4.8 (graded multiplicativity)

`gr_r J(A × B) ≃ Π_{i ≤ r} gr_i J(A) ⊗ gr_{r-i} J(B)` as `K`-vector spaces, for block codes,
over any field and for arbitrary subsets. The abstract statement is `chainConvGradedEquiv`;
here it is transported along `K[σ] ⊗ K[τ] ≃ K[σ ⊕ τ]` using the composition law
`obstruction_block`.
-/

open MvPolynomial TensorProduct Nightfall.Recoverability Nightfall.Composition

namespace Nightfall.Calculus

section Transport

variable {K : Type} [Field K] {σ τ : Type}

/-- The algebra isomorphism `K[σ] ⊗ K[τ] ≃ K[σ ⊕ τ]` as a linear equivalence. -/
noncomputable def polyTensorEquiv :
    (MvPolynomial σ K ⊗[K] MvPolynomial τ K) ≃ₗ[K] MvPolynomial (σ ⊕ τ) K :=
  (MvPolynomial.tensorEquivSum K σ τ K).toLinearEquiv

theorem polyTensorEquiv_tmul (a : MvPolynomial σ K) (b : MvPolynomial τ K) :
    polyTensorEquiv (a ⊗ₜ[K] b) = rename Sum.inl a * rename Sum.inr b := by
  have h1 : ((MvPolynomial.tensorEquivSum K σ τ K).toAlgHom.comp
      (Algebra.TensorProduct.includeLeft (R := K) (S := K))) = rename Sum.inl :=
    MvPolynomial.algHom_ext fun i => by simp
  have h2 : ((MvPolynomial.tensorEquivSum K σ τ K).toAlgHom.comp
      (Algebra.TensorProduct.includeRight (R := K) (A := MvPolynomial σ K))) = rename Sum.inr :=
    MvPolynomial.algHom_ext fun i => by simp
  have e1 := congrArg (fun f : MvPolynomial σ K →ₐ[K] _ => f a) h1
  have e2 := congrArg (fun f : MvPolynomial τ K →ₐ[K] _ => f b) h2
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply] at e1 e2
  rw [polyTensorEquiv, AlgEquiv.toLinearEquiv_apply, ← e1, ← e2]
  change _ = (MvPolynomial.tensorEquivSum K σ τ K) (a ⊗ₜ[K] 1) *
    (MvPolynomial.tensorEquivSum K σ τ K) (1 ⊗ₜ[K] b)
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem map_polyTensorEquiv_map₂ (U : Submodule K (MvPolynomial σ K))
    (V : Submodule K (MvPolynomial τ K)) :
    (Submodule.map₂ (TensorProduct.mk K _ _) U V).map
      (polyTensorEquiv (K := K) (σ := σ) (τ := τ) : _ →ₗ[K] _) = tens U V := by
  rw [Submodule.map_map₂, Submodule.map₂_eq_span_image2, tens]
  congr 1
  ext f
  simp only [Set.mem_image2, Set.mem_setOf_eq, LinearMap.compr₂_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_coe, polyTensorEquiv_tmul, SetLike.mem_coe]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, ha, b, hb, h.symm⟩
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, ha, b, hb, h.symm⟩

/-- `tens I J` is closed under multiplication when `I`, `J` are ideals. -/
theorem mul_mem_tens_ideal (I : Ideal (MvPolynomial σ K)) (J : Ideal (MvPolynomial τ K))
    (c f : MvPolynomial (σ ⊕ τ) K)
    (hf : f ∈ tens (I.restrictScalars K) (J.restrictScalars K)) :
    c * f ∈ tens (I.restrictScalars K) (J.restrictScalars K) := by
  have hc : c ∈ tens (⊤ : Submodule K (MvPolynomial σ K)) (⊤ : Submodule K (MvPolynomial τ K)) := by
    rw [tens_top_top]; trivial
  induction hc using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a', -, b', -, rfl⟩ := hg
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hg
      have : rename Sum.inl a' * rename Sum.inr b' * (rename Sum.inl a * rename Sum.inr b) =
          rename Sum.inl (a' * a) * rename Sum.inr (b' * b) := by
        simp only [map_mul]; ring
      rw [this]
      exact mul_mem_tens (I.mul_mem_left a' ha) (J.mul_mem_left b' hb)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul k x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul k x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- `tens I J` as an ideal. -/
noncomputable def tensIdeal (I : Ideal (MvPolynomial σ K)) (J : Ideal (MvPolynomial τ K)) :
    Ideal (MvPolynomial (σ ⊕ τ) K) where
  carrier := tens (I.restrictScalars K) (J.restrictScalars K)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' c f hf := mul_mem_tens_ideal I J c f hf

/-- The product of extended ideals, as a `K`-subspace, is `tens`. -/
theorem restrictScalars_map_mul_map (I : Ideal (MvPolynomial σ K)) (J : Ideal (MvPolynomial τ K)) :
    (Ideal.map (rename Sum.inl) I * Ideal.map (rename Sum.inr) J).restrictScalars K =
      tens (I.restrictScalars K) (J.restrictScalars K) := by
  apply le_antisymm
  · have hle : Ideal.map (rename Sum.inl) I * Ideal.map (rename Sum.inr) J ≤ tensIdeal I J := by
      rw [Ideal.mul_le]
      intro x hx y hy
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨b, hb, rfl⟩ := hy
          exact mul_mem_tens (K := K) ha hb
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
        | smul c y _ hy =>
          rw [smul_eq_mul, mul_left_comm]; exact mul_mem_tens_ideal I J c _ hy
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
      | smul c x _ hx =>
        rw [smul_eq_mul, mul_assoc]; exact mul_mem_tens_ideal I J c _ hx
    intro f hf
    exact hle hf
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) (Ideal.mem_map_of_mem _ hb)

end Transport

section QuotTransport

variable {K : Type} [Field K] {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y]
  [Module K Y]

/-- A linear equivalence carries `A / B` (for `B` taken inside `A`) to the quotient of images. -/
noncomputable def quotTransport (e : X ≃ₗ[K] Y) (A B : Submodule K X) (A' B' : Submodule K Y)
    (hA : A.map (e : X →ₗ[K] Y) = A') (hB : B.map (e : X →ₗ[K] Y) = B') :
    (↥A ⧸ B.comap A.subtype) ≃ₗ[K] (↥A' ⧸ B'.comap A'.subtype) := by
  subst hA hB
  refine Submodule.Quotient.equiv _ _ (e.submoduleMap A) ?_
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    have := congrArg Subtype.val hxy
    simpa [LinearEquiv.submoduleMap_apply] using this
  · rintro ⟨x, hxB, hxy⟩
    obtain ⟨x', hx'A, hx'y⟩ := hy
    have hxx : x = x' := e.injective (by simpa using hxy.trans hx'y.symm)
    subst hxx
    refine ⟨⟨x, hx'A⟩, hxB, ?_⟩
    ext
    simpa [LinearEquiv.submoduleMap_apply] using hxy

end QuotTransport

section Graded

variable {K : Type} [Field K] [DecidableEq K] {σ τ ι κ : Type} [Fintype ι] [Fintype κ]

/-- An ideal filtration viewed as a chain of `K`-subspaces. -/
def idealChain {R : Type} [CommRing R] [Algebra K R] (J : ℕ → Ideal R) : ℕ → Submodule K R :=
  fun i => (J i).restrictScalars K

/-- The composition law, in tensor form: `J_s(A × B)` is the image of
`Σ_{i ≤ s} J_i(A) ⊗ J_{s-i}(B)` under `K[σ] ⊗ K[τ] ≃ K[σ ⊕ τ]`. -/
theorem obstruction_block_eq_map (φ : ι → MvPolynomial σ K) (ψ : κ → MvPolynomial τ K)
    (A : Set (σ → K)) (B : Set (τ → K)) (s : ℕ) :
    (chainConv (idealChain (K := K) (obstruction φ A)) (idealChain (K := K) (obstruction ψ B)) s).map
        (polyTensorEquiv (K := K) (σ := σ) (τ := τ) : _ →ₗ[K] _) =
      idealChain (K := K) (obstruction (blockCode φ ψ) (prodSet A B)) s := by
  simp only [chainConv, idealChain, obstruction_block, Submodule.map_iSup,
    Submodule.restrictScalars_iSup, map_polyTensorEquiv_map₂, restrictScalars_map_mul_map]

/-- **Corollary 4.8 (graded multiplicativity).** For block codes, over any field and for
arbitrary subsets, `gr_r J(A × B) ≃ Π_{i ≤ r} gr_i J(A) ⊗ gr_{r-i} J(B)`. -/
noncomputable def obstruction_graded_equiv (φ : ι → MvPolynomial σ K) (ψ : κ → MvPolynomial τ K)
    (A : Set (σ → K)) (B : Set (τ → K)) (r : ℕ) :
    (↥(idealChain (K := K) (obstruction (blockCode φ ψ) (prodSet A B)) r) ⧸
        (idealChain (K := K) (obstruction (blockCode φ ψ) (prodSet A B)) (r + 1)).comap
          (idealChain (K := K) (obstruction (blockCode φ ψ) (prodSet A B)) r).subtype) ≃ₗ[K]
      ∀ i : Fin (r + 1), grPiece (idealChain (K := K) (obstruction φ A)) i ⊗[K]
        grPiece (idealChain (K := K) (obstruction ψ B)) (r - i) :=
  (quotTransport polyTensorEquiv _ _ _ _ (obstruction_block_eq_map φ ψ A B r)
      (obstruction_block_eq_map φ ψ A B (r + 1))).symm.trans
    (chainConvGradedEquiv r (fun _ _ h _ hx => obstruction_antitone φ A h hx)
      (fun _ _ h _ hx => obstruction_antitone ψ B h hx))

end Graded

end Nightfall.Calculus
