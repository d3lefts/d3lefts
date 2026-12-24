import Nightfall.RCPP.InitialForms
import Nightfall.Graded
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The certified series is multiplicative (RCPP Theorem 2.1, dimension form)

From `initForms_obstruction_block`: the degree-`r` initial forms of `J_r(A × B)` are
`Σ_{i ≤ r} in_i J_i(A) ⊗ in_{r-i} J_{r-i}(B)`. The summands sit in distinct left degrees, so
the sum is direct, and each summand has dimension `dim · dim`. Hence
`dim in_r J_r(A × B) = Σ_{i ≤ r} dim in_i J_i(A) · dim in_{r-i} J_{r-i}(B)`.
-/

open MvPolynomial Nightfall.Composition Nightfall.Calculus Module

set_option linter.unusedSectionVars false

namespace Nightfall.RCPP

variable {K : Type} [Field K] {σ τ : Type}

section TensDim

theorem finrank_tens (U : Submodule K (MvPolynomial σ K)) (V : Submodule K (MvPolynomial τ K))
    [FiniteDimensional K U] [FiniteDimensional K V] :
    finrank K (tens U V) = finrank K U * finrank K V := by
  rw [← Nightfall.Calculus.map_polyTensorEquiv_map₂, LinearEquiv.finrank_map_eq,
    ← TensorProduct.range_mapIncl]
  rw [LinearMap.finrank_range_of_inj
    (TensorProduct.map_injective_of_flat_flat _ _ U.injective_subtype V.injective_subtype)]
  exact Module.finrank_tensorProduct

instance tens_finiteDimensional (U : Submodule K (MvPolynomial σ K))
    (V : Submodule K (MvPolynomial τ K)) [FiniteDimensional K U] [FiniteDimensional K V] :
    FiniteDimensional K (tens U V) := by
  rw [← Nightfall.Calculus.map_polyTensorEquiv_map₂, ← TensorProduct.range_mapIncl,
    LinearMap.range_eq_map]
  infer_instance

end TensDim

section LeftDegree

/-- Left degree on `σ ⊕ τ`: count only the left variables. -/
def leftW : σ ⊕ τ → ℕ := Sum.elim 1 0

theorem weight_mapDomain {α β : Type*} (w : β → ℕ) (f : α → β) (u : α →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index]
  · rfl
  · intro b; simp
  · intro b m n; simp only [smul_eq_mul]; ring

theorem isWeightedHomogeneous_rename {α β : Type*} (w : β → ℕ) (f : α → β)
    {p : MvPolynomial α K} {m : ℕ} (hp : IsWeightedHomogeneous (w ∘ f) p m) :
    IsWeightedHomogeneous w (rename f p) m := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f p d hd
  rw [weight_mapDomain]
  exact hp hu

theorem isWeightedHomogeneous_leftW_inl {p : MvPolynomial σ K} {i : ℕ} (hp : p.IsHomogeneous i) :
    IsWeightedHomogeneous (leftW (σ := σ) (τ := τ)) (rename Sum.inl p) i := by
  apply isWeightedHomogeneous_rename
  have : (leftW (σ := σ) (τ := τ) ∘ Sum.inl) = (1 : σ → ℕ) := by
    funext x; rfl
  rw [this]; exact hp

theorem isWeightedHomogeneous_leftW_inr (p : MvPolynomial τ K) :
    IsWeightedHomogeneous (leftW (σ := σ) (τ := τ)) (rename Sum.inr p) 0 := by
  apply isWeightedHomogeneous_rename
  intro d _
  have : (leftW (σ := σ) (τ := τ) ∘ Sum.inr) = (0 : τ → ℕ) := by
    funext x; rfl
  rw [this]; simp [Finsupp.weight_apply]

theorem tens_le_leftDegree {U : Submodule K (MvPolynomial σ K)}
    (V : Submodule K (MvPolynomial τ K)) {i : ℕ} (hU : U ≤ homogeneousSubmodule σ K i) :
    tens U V ≤ weightedHomogeneousSubmodule K (leftW (σ := σ) (τ := τ)) i := by
  rw [tens, Submodule.span_le]
  rintro x ⟨a, ha, b, _, rfl⟩
  have := (isWeightedHomogeneous_leftW_inl (τ := τ) (hU ha)).mul
    (isWeightedHomogeneous_leftW_inr (σ := σ) b)
  rw [add_zero] at this
  exact this

theorem iSupIndep_leftDegree :
    iSupIndep (weightedHomogeneousSubmodule K (leftW (σ := σ) (τ := τ))) := by
  classical
  let _ := weightedDecomposition K (leftW (σ := σ) (τ := τ))
  exact (DirectSum.Decomposition.isInternal _).submodule_iSupIndep

end LeftDegree

section SumDim

variable {M : Type} [AddCommGroup M] [Module K M]

/-- Finite sums of subspaces dominated by an independent family have additive dimension. -/
theorem finrank_biSup_range {W T : ℕ → Submodule K M} (hW : iSupIndep W) (hT : ∀ i, T i ≤ W i)
    [∀ i, FiniteDimensional K (T i)] (n : ℕ) :
    finrank K ↥(⨆ i ∈ Finset.range n, T i) = ∑ i ∈ Finset.range n, finrank K (T i) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, ← Finset.sup_eq_iSup, Finset.sup_empty, Finset.sum_empty]
    exact finrank_bot K M
  | succ n ih =>
    have hsplit : (⨆ i ∈ Finset.range (n + 1), T i) = (⨆ i ∈ Finset.range n, T i) ⊔ T n := by
      rw [Finset.range_add_one, Finset.iSup_insert, sup_comm]
    have hfin : FiniteDimensional K ↥(⨆ i ∈ Finset.range n, T i) := by
      rw [← Finset.sup_eq_iSup]; infer_instance
    have hdisj : Disjoint (T n) (⨆ i ∈ Finset.range n, T i) := by
      have h1 := hW.disjoint_biSup (x := n) (y := (Finset.range n : Set ℕ)) (by simp)
      refine Disjoint.mono (hT n) ?_ h1
      refine iSup₂_le fun i hi => le_iSup₂_of_le (f := fun i (_ : i ∈ (Finset.range n : Set ℕ)) => W i)
        i (by simpa using hi) (hT i)
    rw [hsplit, Finset.sum_range_succ, ← ih]
    have := Submodule.finrank_sup_add_finrank_inf_eq (⨆ i ∈ Finset.range n, T i) (T n)
    rw [disjoint_iff.mp hdisj.symm, finrank_bot, add_zero] at this
    exact this

end SumDim

section Series

variable {σ' τ' ι κ : Type} [Fintype ι] [Fintype κ]

theorem initForms_le_homogeneous (d : ℕ) (I : Ideal (MvPolynomial σ K)) :
    initForms d I ≤ homogeneousSubmodule σ K d := by
  intro x hx
  obtain ⟨f, _, rfl⟩ := mem_initForms.mp hx
  exact homogeneousComponent_isHomogeneous d f

instance initForms_finiteDimensional [Finite σ] (d : ℕ) (I : Ideal (MvPolynomial σ K)) :
    FiniteDimensional K (initForms d I) := by
  have : FiniteDimensional K (homogeneousSubmodule σ K d) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ K d)
  exact Submodule.finiteDimensional_of_le (initForms_le_homogeneous d I)

/-- **RCPP Theorem 2.1 (multiplicativity of the certified series).** For affine codes with
the origin among the message points and finitely many variables,
`dim in_r J_r(A × B) = Σ_{i ≤ r} dim in_i J_i(A) · dim in_{r-i} J_{r-i}(B)`; that is, the
series `Γ(t) = Σ_r dim in_r J_r · t^r` of a block product is the product of the series. -/
theorem finrank_initForms_obstruction_block [DecidableEq K] [Infinite K] [Finite σ'] [Finite τ']
    (φ : ι → MvPolynomial σ' K) (ψ : κ → MvPolynomial τ' K)
    (hφ : IsAffineCode φ) (hψ : IsAffineCode ψ)
    {A : Set (σ' → K)} {B : Set (τ' → K)} (hA : (0 : σ' → K) ∈ A) (hB : (0 : τ' → K) ∈ B)
    (r : ℕ) :
    finrank K (initForms r (obstruction (blockCode φ ψ) (prodSet A B) r)) =
      ∑ i ∈ Finset.range (r + 1),
        finrank K (initForms i (obstruction φ A i)) *
          finrank K (initForms (r - i) (obstruction ψ B (r - i))) := by
  rw [initForms_obstruction_block φ ψ hφ hψ hA hB r]
  rw [finrank_biSup_range (iSupIndep_leftDegree (K := K) (σ := σ') (τ := τ'))
    (fun i => tens_le_leftDegree _ (initForms_le_homogeneous i (obstruction φ A i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact finrank_tens _ _

end Series

end Nightfall.RCPP
