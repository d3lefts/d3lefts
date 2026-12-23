import Nightfall.Ideals
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps

/-!
# The composition law for obstruction filtrations

*The Calculus of Structure*, Chapter 10.

For chains of sets `Z 0 = ∅ ⊆ Z 1 ⊆ ⋯` in `σ → K` and `W 0 = ∅ ⊆ W 1 ⊆ ⋯` in `τ → K`,
over any field `K`,

  `I(⋃_{i+j=r+1} Z i × W j) = ∑_{i+j=r} I(Z i) · I(W j)`

in `K[σ ⊕ τ]` (`vanishingIdeal_iUnion_prod`). The edit-ideal composition law is the
special case where `Z i` and `W j` are the edit neighbourhoods of two encoded sets.

The proof is the one in the monograph: peel off one budget level at a time with the
relative product lemma `mem_tens_sup_of_evalLeft_mem`, which chooses a complement and a
finite basis of the span of the finitely many coefficient vectors that occur.
-/

open MvPolynomial

namespace Nightfall.Composition

open Nightfall.Recoverability

variable {K σ τ : Type*} [Field K]

/-- The product of a set of left points and a set of right points. -/
def prodSet (Z : Set (σ → K)) (W : Set (τ → K)) : Set (σ ⊕ τ → K) :=
  {x | (fun i => x (Sum.inl i)) ∈ Z ∧ (fun j => x (Sum.inr j)) ∈ W}

/-- The `K`-span of products `a(left) * b(right)` with `a ∈ U`, `b ∈ V`. -/
noncomputable def tens (U : Submodule K (MvPolynomial σ K)) (V : Submodule K (MvPolynomial τ K)) :
    Submodule K (MvPolynomial (σ ⊕ τ) K) :=
  Submodule.span K
    {f | ∃ a ∈ U, ∃ b ∈ V, f = rename Sum.inl a * rename Sum.inr b}

/-- Substitute a point for the left variables. -/
noncomputable def evalLeft (z : σ → K) :
    MvPolynomial (σ ⊕ τ) K →ₐ[K] MvPolynomial τ K :=
  aeval (Sum.elim (fun i => C (z i)) X)

theorem evalLeft_inl (z : σ → K) (a : MvPolynomial σ K) :
    evalLeft (τ := τ) z (rename Sum.inl a) = C (eval z a) := by
  have h : (evalLeft (τ := τ) z).comp (rename Sum.inl) =
      (IsScalarTower.toAlgHom K K (MvPolynomial τ K)).comp (aeval z) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [evalLeft, MvPolynomial.algebraMap_eq]
  have := congrArg (fun φ => φ a) h
  simpa [MvPolynomial.algebraMap_eq, MvPolynomial.coe_aeval_eq_eval] using this

theorem evalLeft_inr (z : σ → K) (b : MvPolynomial τ K) :
    evalLeft z (rename Sum.inr b) = b := by
  have h : (evalLeft (τ := τ) z).comp (rename Sum.inr) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [evalLeft]
  simpa using congrArg (fun φ => φ b) h

theorem eval_evalLeft (z : σ → K) (w : τ → K) (f : MvPolynomial (σ ⊕ τ) K) :
    eval w (evalLeft z f) = eval (Sum.elim z w) f := by
  have h : (aeval w).comp (evalLeft (τ := τ) z) = aeval (Sum.elim z w) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i <;> simp [evalLeft]
  have := congrArg (fun φ => φ f) h
  simpa [MvPolynomial.coe_aeval_eq_eval] using this

theorem evalLeft_mem_vanishingIdeal {Z : Set (σ → K)} {W : Set (τ → K)}
    {f : MvPolynomial (σ ⊕ τ) K} (hf : f ∈ vanishingIdeal (prodSet Z W))
    {z : σ → K} (hz : z ∈ Z) : evalLeft z f ∈ vanishingIdeal W := by
  rw [mem_vanishingIdeal] at hf ⊢
  intro w hw
  rw [eval_evalLeft]
  apply hf
  exact ⟨by simpa using hz, by simpa using hw⟩

/-- `evalLeft z` kills the span of products whose left factors vanish at `z`. -/
theorem evalLeft_tens_eq_zero {U : Submodule K (MvPolynomial σ K)}
    {V : Submodule K (MvPolynomial τ K)} {z : σ → K}
    (hU : ∀ a ∈ U, eval z a = 0) {f : MvPolynomial (σ ⊕ τ) K} (hf : f ∈ tens U V) :
    evalLeft z f = 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, -, rfl⟩ := hx
    simp [map_mul, evalLeft_inl, evalLeft_inr, hU a ha]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

theorem tens_mono {U U' : Submodule K (MvPolynomial σ K)}
    {V V' : Submodule K (MvPolynomial τ K)} (hU : U ≤ U') (hV : V ≤ V') :
    tens U V ≤ tens U' V' := by
  apply Submodule.span_mono
  rintro f ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, hU ha, b, hV hb, rfl⟩

theorem mul_mem_tens {U : Submodule K (MvPolynomial σ K)}
    {V : Submodule K (MvPolynomial τ K)} {a b} (ha : a ∈ U) (hb : b ∈ V) :
    rename Sum.inl a * rename Sum.inr b ∈ tens U V :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

/-- Every polynomial in `σ ⊕ τ` is a sum of products of a left and a right polynomial. -/
theorem tens_top_top : tens (⊤ : Submodule K (MvPolynomial σ K))
    (⊤ : Submodule K (MvPolynomial τ K)) = ⊤ := by
  rw [eq_top_iff]
  rintro f -
  induction f using MvPolynomial.induction_on with
  | C c =>
    have : (C c : MvPolynomial (σ ⊕ τ) K) = rename Sum.inl (C c) * rename Sum.inr 1 := by
      simp
    rw [this]
    exact mul_mem_tens trivial trivial
  | add p q hp hq => exact Submodule.add_mem _ hp hq
  | mul_X p n hp =>
    -- multiplication by a variable preserves the span of products
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, -, b, -, rfl⟩ := hx
      cases n with
      | inl i =>
        have : rename Sum.inl a * rename Sum.inr b * X (Sum.inl i) =
            rename Sum.inl (a * X i) * rename Sum.inr b := by
          simp [map_mul]; ring
        rw [this]; exact mul_mem_tens trivial trivial
      | inr j =>
        have : rename Sum.inl a * rename Sum.inr b * X (Sum.inr j) =
            rename Sum.inl a * rename Sum.inr (b * X j) := by
          simp [map_mul]; ring
        rw [this]; exact mul_mem_tens trivial trivial
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- A finite representation of an element of `tens ⊤ V'`. -/
theorem exists_sum_of_mem_tens_top {V' : Submodule K (MvPolynomial τ K)}
    {b : MvPolynomial (σ ⊕ τ) K} (hb : b ∈ tens ⊤ V') :
    ∃ (n : ℕ) (a : Fin n → MvPolynomial σ K) (v : Fin n → MvPolynomial τ K),
      (∀ i, v i ∈ V') ∧ b = ∑ i, rename Sum.inl (a i) * rename Sum.inr (v i) := by
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp hb
  have hgi : ∀ i, ∃ a : MvPolynomial σ K, ∃ v : MvPolynomial τ K, v ∈ V' ∧
      (g i : MvPolynomial (σ ⊕ τ) K) = rename Sum.inl a * rename Sum.inr v := by
    intro i
    obtain ⟨a, -, v, hv, h⟩ := (g i).property
    exact ⟨a, v, hv, h⟩
  choose a v hv hav using hgi
  refine ⟨n, fun i => c i • a i, v, hv, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hav i, map_smul, smul_mul_assoc]

/-- The relative product lemma. If `b` has right factors in `V'` and, for every
`z ∈ Z`, substituting `z` lands in `V ≤ V'`, then `b ∈ tens ⊤ V ⊔ tens I(Z) V'`. -/
theorem mem_tens_sup_of_evalLeft_mem (Z : Set (σ → K))
    {V V' : Submodule K (MvPolynomial τ K)} (hVV' : V ≤ V')
    {b : MvPolynomial (σ ⊕ τ) K} (hb : b ∈ tens ⊤ V')
    (hz : ∀ z ∈ Z, evalLeft z b ∈ V) :
    b ∈ tens ⊤ V ⊔ tens ((vanishingIdeal Z).restrictScalars K) V' := by
  classical
  obtain ⟨n, a, v, hv, rfl⟩ := exists_sum_of_mem_tens_top hb
  obtain ⟨C', hC⟩ := Submodule.exists_isCompl V
  -- projection onto the complement `C'` along `V`, as an endomorphism
  let π : MvPolynomial τ K →ₗ[K] MvPolynomial τ K := C'.projection V hC.symm
  have hπker : ∀ x ∈ V, π x = 0 := fun x hx =>
    (Submodule.projection_apply_eq_zero_iff hC.symm).mpr hx
  have hπsub : ∀ x, x - π x ∈ V := by
    intro x
    rw [← Submodule.projection_eq_self_sub_projection hC.symm x]
    exact Submodule.projection_apply_mem _ x
  let c : Fin n → MvPolynomial τ K := fun i => π (v i)
  have hcV' : ∀ i, c i ∈ V' := by
    intro i
    have h1 := hπsub (v i)
    have : c i = v i - (v i - c i) := by ring
    rw [this]
    exact V'.sub_mem (hv i) (hVV' h1)
  -- the finite-dimensional span of the complement components
  let G : Submodule K (MvPolynomial τ K) := Submodule.span K (Set.range c)
  have : FiniteDimensional K G := FiniteDimensional.span_of_finite K (Set.finite_range c)
  let e := Module.Basis.ofVectorSpace K G
  have : Fintype (Module.Basis.ofVectorSpaceIndex K G) := FiniteDimensional.fintypeBasisIndex e
  have hcG : ∀ i, c i ∈ G := fun i => Submodule.subset_span ⟨i, rfl⟩
  let coord : Fin n → Module.Basis.ofVectorSpaceIndex K G → K := fun i k => e.repr ⟨c i, hcG i⟩ k
  let h : Module.Basis.ofVectorSpaceIndex K G → MvPolynomial σ K :=
    fun k => ∑ i, coord i k • a i
  have hGV' : G ≤ V' := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hcV' i)
  -- `h k` vanishes on `Z`
  have hh : ∀ k, h k ∈ vanishingIdeal Z := by
    intro k
    rw [mem_vanishingIdeal]
    intro z hzZ
    have hev := hz z hzZ
    simp only [map_sum, map_mul, evalLeft_inl, evalLeft_inr] at hev
    -- `∑ eval z (a i) • v i ∈ V`, so its projection vanishes
    have hsum : (∑ i, eval z (a i) • c i : MvPolynomial τ K) = 0 := by
      have h0 := hπker _ hev
      have : π (∑ i, C (eval z (a i)) * v i) = ∑ i, eval z (a i) • c i := by
        simp only [c, map_sum, C_mul', map_smul]
      rw [← this, h0]
    have hsumG : (∑ i, eval z (a i) • (⟨c i, hcG i⟩ : G)) = 0 := by
      apply Subtype.ext
      simpa using hsum
    have hk : ∑ i, eval z (a i) * coord i k = 0 := by
      have := congrArg (fun x => e.repr x k) hsumG
      simp only [map_sum, Finset.sum_apply'] at this
      simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero,
        Pi.zero_apply] using this
    have hev2 : eval z (h k) = ∑ i, coord i k * eval z (a i) := by
      simp [h, map_sum, MvPolynomial.smul_eval]
    rw [hev2, ← hk]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- reassemble
  have hsplit : (∑ i, rename Sum.inl (a i) * rename Sum.inr (v i)) =
      (∑ i, rename Sum.inl (a i) * rename Sum.inr (v i - c i)) +
      ∑ k, rename Sum.inl (h k) * rename Sum.inr ((e k : G) : MvPolynomial τ K) := by
    have hc : ∀ i, c i = ∑ k, coord i k • ((e k : G) : MvPolynomial τ K) := by
      intro i
      have := congrArg Subtype.val (e.sum_repr ⟨c i, hcG i⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have : (∑ i, rename Sum.inl (a i) * rename Sum.inr (c i)) =
        ∑ k, rename Sum.inl (h k) * rename Sum.inr ((e k : G) : MvPolynomial τ K) := by
      simp only [hc, h, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
        mul_smul_comm]
      rw [Finset.sum_comm]
    rw [← this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← map_add, sub_add_cancel]
  rw [hsplit]
  refine Submodule.add_mem_sup ?_ ?_
  · refine Submodule.sum_mem _ fun i _ => mul_mem_tens trivial ?_
    exact hπsub (v i)
  · refine Submodule.sum_mem _ fun k _ => mul_mem_tens (hh k) ?_
    exact hGV' (e k).property


/-! ## The composition law for chains -/

section Chains

variable (Z : ℕ → Set (σ → K)) (W : ℕ → Set (τ → K))

/-- `⋃_{i+j=r+1} Z i × W j`, written with `i ≤ r+1`. -/
def unionSet (r : ℕ) : Set (σ ⊕ τ → K) :=
  ⋃ i ∈ Finset.range (r + 2), prodSet (Z i) (W (r + 1 - i))

theorem mem_vanishingIdeal_unionSet {r : ℕ} {f : MvPolynomial (σ ⊕ τ) K} :
    f ∈ vanishingIdeal (unionSet Z W r) ↔
      ∀ i ∈ Finset.range (r + 2), f ∈ vanishingIdeal (prodSet (Z i) (W (r + 1 - i))) := by
  simp only [mem_vanishingIdeal, unionSet, Set.mem_iUnion]
  constructor
  · intro h i hi x hx; exact h x ⟨i, hi, hx⟩
  · rintro h x ⟨i, hi, hx⟩; exact h i hi x hx

variable {Z W}

/-- Peeling: after `k` steps, `f` lies in the part already found plus `tens ⊤ I(W k)`. -/
theorem peel (hZ : Monotone Z) (hW : Monotone W) (hW0 : W 0 = ∅) {r : ℕ}
    {f : MvPolynomial (σ ⊕ τ) K} (hf : f ∈ vanishingIdeal (unionSet Z W r)) :
    ∀ k ≤ r, f ∈ (⨆ i ∈ Finset.Ioc (r - k) r,
        tens ((vanishingIdeal (Z i)).restrictScalars K)
          ((vanishingIdeal (W (r - i))).restrictScalars K)) ⊔
      tens ⊤ ((vanishingIdeal (W k)).restrictScalars K) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : (vanishingIdeal (W 0)).restrictScalars K = ⊤ := by
      rw [hW0, eq_top_iff]
      intro g _
      simp [mem_vanishingIdeal]
    rw [h0, tens_top_top]
    exact Submodule.mem_sup_right trivial
  | succ k ih =>
    intro hk
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (ih (Nat.le_of_succ_le hk))
    set i0 := r - k with hi0
    have hi0pos : 1 ≤ i0 := by omega
    -- `a` is killed by substituting any point of `Z i0`
    have hka : ∀ z ∈ Z i0, evalLeft z a = 0 := by
      intro z hz
      have hle : (⨆ i ∈ Finset.Ioc (r - k) r,
          tens ((vanishingIdeal (Z i)).restrictScalars K)
            ((vanishingIdeal (W (r - i))).restrictScalars K)) ≤
          LinearMap.ker (evalLeft (τ := τ) z).toLinearMap := by
        refine iSup₂_le fun i hi => ?_
        intro g hg
        rw [LinearMap.mem_ker]
        refine evalLeft_tens_eq_zero (fun u hu => ?_) hg
        have hzi : z ∈ Z i := hZ (by simp [Finset.mem_Ioc] at hi; omega) hz
        exact (mem_vanishingIdeal _ _).mp hu z hzi
      exact hle ha
    have hzb : ∀ z ∈ Z i0, evalLeft z b ∈ (vanishingIdeal (W (k + 1))).restrictScalars K := by
      intro z hz
      have hmem : prodSet (Z i0) (W (k + 1)) ⊆ unionSet Z W r := by
        intro x hx
        simp only [unionSet, Set.mem_iUnion]
        refine ⟨i0, by simp [Finset.mem_range]; omega, ?_⟩
        have : r + 1 - i0 = k + 1 := by omega
        rw [this]; exact hx
      have hfz := evalLeft_mem_vanishingIdeal (vanishingIdeal_antitone hmem hf) hz
      have : evalLeft z b = evalLeft z (a + b) - evalLeft z a := by simp
      rw [this, hka z hz, sub_zero]
      exact hfz
    have hVV : (vanishingIdeal (W (k + 1))).restrictScalars K ≤
        (vanishingIdeal (W k)).restrictScalars K := by
      intro g hg
      exact vanishingIdeal_antitone (hW (Nat.le_succ k)) hg
    have hb' := mem_tens_sup_of_evalLeft_mem (Z i0) hVV hb hzb
    obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.mp hb'
    have hIoc : Finset.Ioc (r - (k + 1)) r = insert i0 (Finset.Ioc (r - k) r) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hrk : r - i0 = k := by omega
    rw [hIoc]
    rw [Finset.iSup_insert]
    -- regroup `a + (b1 + b2)` with `b2` in the new summand
    have hb2' : b2 ∈ tens ((vanishingIdeal (Z i0)).restrictScalars K)
        ((vanishingIdeal (W (r - i0))).restrictScalars K) := by
      rw [hrk]; exact hb2
    have : a + (b1 + b2) = (b2 + a) + b1 := by abel
    rw [this]
    refine Submodule.add_mem_sup ?_ hb1
    exact Submodule.add_mem_sup hb2' ha

/-- The vanishing ideal of `⋃_{i+j=r+1} Z i × W j`, as a sum of `K`-spans of products. -/
theorem vanishingIdeal_unionSet_le_tens (hZ : Monotone Z) (hW : Monotone W) (hZ0 : Z 0 = ∅)
    (hW0 : W 0 = ∅) (r : ℕ) :
    ((vanishingIdeal (unionSet Z W r)).restrictScalars K) ≤
      ⨆ i ∈ Finset.range (r + 1), tens ((vanishingIdeal (Z i)).restrictScalars K)
        ((vanishingIdeal (W (r - i))).restrictScalars K) := by
  intro f hf
  have h := peel hZ hW hW0 hf r le_rfl
  have hU0 : (vanishingIdeal (Z 0)).restrictScalars K = ⊤ := by
    rw [hZ0, eq_top_iff]; intro g _; simp [mem_vanishingIdeal]
  have hrange : Finset.range (r + 1) = insert 0 (Finset.Ioc 0 r) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hrange, Finset.iSup_insert, hU0, Nat.sub_zero, sup_comm]
  simpa using h

/-- **Composition law for chains.** Over any field, for chains `∅ = Z 0 ⊆ Z 1 ⊆ ⋯` and
`∅ = W 0 ⊆ W 1 ⊆ ⋯`, `I(⋃_{i+j=r+1} Z i × W j) = ∑_{i+j=r} I(Z i) I(W j)`. -/
theorem vanishingIdeal_unionSet (hZ : Monotone Z) (hW : Monotone W) (hZ0 : Z 0 = ∅)
    (hW0 : W 0 = ∅) (r : ℕ) :
    vanishingIdeal (unionSet Z W r) =
      ⨆ i ∈ Finset.range (r + 1),
        Ideal.map (rename Sum.inl) (vanishingIdeal (Z i)) *
          Ideal.map (rename Sum.inr) (vanishingIdeal (W (r - i))) := by
  apply le_antisymm
  · intro f hf
    have h := vanishingIdeal_unionSet_le_tens hZ hW hZ0 hW0 r hf
    have hle : (⨆ i ∈ Finset.range (r + 1), tens ((vanishingIdeal (Z i)).restrictScalars K)
        ((vanishingIdeal (W (r - i))).restrictScalars K)) ≤
        (⨆ i ∈ Finset.range (r + 1),
          Ideal.map (rename Sum.inl) (vanishingIdeal (Z i)) *
            Ideal.map (rename Sum.inr) (vanishingIdeal (W (r - i)))).restrictScalars K := by
      refine iSup₂_le fun i hi => ?_
      refine Submodule.span_le.mpr ?_
      rintro g ⟨u, hu, v, hv, rfl⟩
      have hmem : rename Sum.inl u * rename Sum.inr v ∈
          Ideal.map (rename Sum.inl) (vanishingIdeal (Z i)) *
            Ideal.map (rename Sum.inr) (vanishingIdeal (W (r - i))) :=
        Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hu) (Ideal.mem_map_of_mem _ hv)
      have hle2 : Ideal.map (rename Sum.inl) (vanishingIdeal (Z i)) *
            Ideal.map (rename Sum.inr) (vanishingIdeal (W (r - i))) ≤
          ⨆ j ∈ Finset.range (r + 1), Ideal.map (rename Sum.inl) (vanishingIdeal (Z j)) *
            Ideal.map (rename Sum.inr) (vanishingIdeal (W (r - j))) :=
        le_iSup₂ (f := fun j (_ : j ∈ Finset.range (r + 1)) =>
          Ideal.map (rename Sum.inl) (vanishingIdeal (Z j)) *
            Ideal.map (rename Sum.inr) (vanishingIdeal (W (r - j)))) i hi
      exact (Submodule.restrictScalars_mem K _ _).mpr (hle2 hmem)
    exact hle h
  · refine iSup₂_le fun i hi => ?_
    intro f hf
    rw [mem_vanishingIdeal_unionSet]
    intro i' hi'
    by_cases hii : i' ≤ i
    · -- the left factor vanishes on `Z i' ⊆ Z i`
      have hL : Ideal.map (rename Sum.inl) (vanishingIdeal (Z i)) ≤
          vanishingIdeal (prodSet (Z i') (W (r + 1 - i'))) := by
        rw [Ideal.map_le_iff_le_comap]
        intro u hu
        rw [Ideal.mem_comap, mem_vanishingIdeal]
        intro x hx
        rw [eval_rename]
        have h1 : (fun j => x (Sum.inl j)) ∈ Z i := hZ hii hx.1
        exact (mem_vanishingIdeal _ _).mp hu _ h1
      exact hL (Ideal.mul_le_left hf)
    · have hR : Ideal.map (rename Sum.inr) (vanishingIdeal (W (r - i))) ≤
          vanishingIdeal (prodSet (Z i') (W (r + 1 - i'))) := by
        rw [Ideal.map_le_iff_le_comap]
        intro v hv
        rw [Ideal.mem_comap, mem_vanishingIdeal]
        intro x hx
        rw [eval_rename]
        have h2 : (fun j => x (Sum.inr j)) ∈ W (r - i) := hW (by omega) hx.2
        exact (mem_vanishingIdeal _ _).mp hv _ h2
      exact hR (Ideal.mul_le_right hf)

end Chains

/-! ## Edit chains and the edit-ideal composition law -/

section Edits

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq K]

/-- Hamming distance, written as a sum so that it splits over `ι ⊕ κ`. -/
def hamming {ι : Type*} [Fintype ι] (x y : ι → K) : ℕ := ∑ i, if x i = y i then 0 else 1

/-- The `s`-edit neighbourhood of a set of words. -/
def editNbhd {ι : Type*} [Fintype ι] (Y : Set (ι → K)) (s : ℕ) : Set (ι → K) :=
  {x | ∃ y ∈ Y, hamming x y ≤ s}

/-- The edit chain: `editChain Y 0 = ∅` and `editChain Y (r+1) = E^r(Y)`, so `Z_r = E^{r-1}`. -/
def editChain {ι : Type*} [Fintype ι] (Y : Set (ι → K)) : ℕ → Set (ι → K)
  | 0 => ∅
  | r + 1 => editNbhd Y r

theorem editChain_mono {ι : Type*} [Fintype ι] (Y : Set (ι → K)) : Monotone (editChain Y) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  cases n with
  | zero => exact absurd hx (Set.notMem_empty x)
  | succ n =>
    obtain ⟨y, hy, hd⟩ := hx
    exact ⟨y, hy, by omega⟩

theorem hamming_sum (x y : ι ⊕ κ → K) :
    hamming x y = hamming (fun i => x (Sum.inl i)) (fun i => y (Sum.inl i)) +
      hamming (fun j => x (Sum.inr j)) (fun j => y (Sum.inr j)) := by
  simp only [hamming, Fintype.sum_sum_type]

/-- **Additivity of edits.** The edit chain of a block set is the union of products of
the factor chains: `Z^{A×B}_r = ⋃_{i+j=r+1} Z^A_i × Z^B_j`. -/
theorem editChain_prodSet (Y : Set (ι → K)) (W : Set (κ → K)) (r : ℕ) :
    editChain (prodSet Y W) r = unionSet (editChain Y) (editChain W) r := by
  ext x
  simp only [unionSet, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · intro hx
    cases r with
    | zero => exact absurd hx (Set.notMem_empty x)
    | succ s =>
      obtain ⟨y, hy, hd⟩ := hx
      rw [hamming_sum] at hd
      set d1 := hamming (fun i => x (Sum.inl i)) (fun i => y (Sum.inl i))
      set d2 := hamming (fun j => x (Sum.inr j)) (fun j => y (Sum.inr j))
      refine ⟨d1 + 1, by omega, ⟨_, hy.1, le_rfl⟩, ?_⟩
      have : s + 1 + 1 - (d1 + 1) = (s - d1) + 1 := by omega
      rw [this]
      exact ⟨_, hy.2, by omega⟩
  · rintro ⟨i, hi, hl, hr⟩
    cases i with
    | zero => exact absurd hl (Set.notMem_empty _)
    | succ a =>
      obtain ⟨y, hy, hdy⟩ := hl
      have hb : ∃ b, r + 1 - (a + 1) = b + 1 := by
        rcases h : r + 1 - (a + 1) with _ | b
        · rw [h] at hr; exact absurd hr (Set.notMem_empty _)
        · exact ⟨b, rfl⟩
      obtain ⟨b, hb⟩ := hb
      rw [hb] at hr
      obtain ⟨w, hw, hdw⟩ := hr
      have hr1 : r = a + b + 1 := by omega
      subst hr1
      refine ⟨Sum.elim y w, ⟨by simpa using hy, by simpa using hw⟩, ?_⟩
      rw [hamming_sum]
      have e1 : (fun i => (Sum.elim y w : ι ⊕ κ → K) (Sum.inl i)) = y := rfl
      have e2 : (fun j => (Sum.elim y w : ι ⊕ κ → K) (Sum.inr j)) = w := rfl
      rw [e1, e2]
      omega

/-- **Composition law for vanishing ideals of edit chains.** -/
theorem vanishingIdeal_editChain_prodSet (Y : Set (ι → K)) (W : Set (κ → K)) (r : ℕ) :
    vanishingIdeal (editChain (prodSet Y W) r) =
      ⨆ i ∈ Finset.range (r + 1),
        Ideal.map (rename Sum.inl) (vanishingIdeal (editChain Y i)) *
          Ideal.map (rename Sum.inr) (vanishingIdeal (editChain W (r - i))) := by
  rw [editChain_prodSet]
  exact vanishingIdeal_unionSet (editChain_mono Y) (editChain_mono W) rfl rfl r

/-! ### Pullback through a code -/

variable {σ' τ' : Type*}

/-- The code map `a ↦ (φ_i(a))_i` given by polynomial coordinates. -/
noncomputable def encode {ι : Type*} (φ : ι → MvPolynomial σ' K) (a : σ' → K) : ι → K :=
  fun i => eval a (φ i)

/-- Coordinates of the block code `Φ ⊕ Ψ`. -/
noncomputable def blockCode (φ : ι → MvPolynomial σ' K) (ψ : κ → MvPolynomial τ' K) :
    ι ⊕ κ → MvPolynomial (σ' ⊕ τ') K :=
  Sum.elim (fun i => rename Sum.inl (φ i)) (fun j => rename Sum.inr (ψ j))

/-- The obstruction filtration `J_r = Φ^* I(Z_r)`, `Z_r = E^{r-1}(Φ(A))`. -/
noncomputable def obstruction {ι : Type*} [Fintype ι] (φ : ι → MvPolynomial σ' K)
    (A : Set (σ' → K)) (r : ℕ) : Ideal (MvPolynomial σ' K) :=
  Ideal.map (aeval φ) (vanishingIdeal (editChain (encode φ '' A) r))

theorem encode_blockCode_image (φ : ι → MvPolynomial σ' K) (ψ : κ → MvPolynomial τ' K)
    (A : Set (σ' → K)) (B : Set (τ' → K)) :
    encode (blockCode φ ψ) '' prodSet A B = prodSet (encode φ '' A) (encode ψ '' B) := by
  ext x
  constructor
  · rintro ⟨c, ⟨hcA, hcB⟩, rfl⟩
    refine ⟨⟨_, hcA, ?_⟩, ⟨_, hcB, ?_⟩⟩ <;>
    · funext k; simp [encode, blockCode, eval_rename, Function.comp_def]
  · rintro ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩
    refine ⟨Sum.elim a b, ⟨by simpa using ha, by simpa using hb⟩, ?_⟩
    funext k
    cases k with
    | inl i =>
      have := congrFun hax i
      simp only [encode] at this
      simp [encode, blockCode, eval_rename, Function.comp_def, ← this]
    | inr j =>
      have := congrFun hbx j
      simp only [encode] at this
      simp [encode, blockCode, eval_rename, Function.comp_def, ← this]

theorem aeval_blockCode_comp_inl (φ : ι → MvPolynomial σ' K) (ψ : κ → MvPolynomial τ' K) :
    (aeval (blockCode φ ψ)).comp (rename (Sum.inl : ι → ι ⊕ κ)) =
      (rename Sum.inl).comp (aeval φ) := by
  apply MvPolynomial.algHom_ext; intro i; simp [blockCode]

theorem aeval_blockCode_comp_inr (φ : ι → MvPolynomial σ' K) (ψ : κ → MvPolynomial τ' K) :
    (aeval (blockCode φ ψ)).comp (rename (Sum.inr : κ → ι ⊕ κ)) =
      (rename Sum.inr).comp (aeval ψ) := by
  apply MvPolynomial.algHom_ext; intro j; simp [blockCode]

theorem map_map_algHom {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra K R] [Algebra K S] [Algebra K T] (f : R →ₐ[K] S) (g : S →ₐ[K] T) (I : Ideal R) :
    Ideal.map g (Ideal.map f I) = Ideal.map (g.comp f) I :=
  Ideal.map_map (f := f.toRingHom) (g := g.toRingHom) (I := I)

/-- **The edit-ideal composition law (Theorem IV).** For block codes over any field and
any sets `A`, `B`, `J_r(A × B; Φ ⊕ Ψ) = ∑_{i+j=r} J_i(A; Φ) J_j(B; Ψ)`. -/
theorem obstruction_block (φ : ι → MvPolynomial σ' K) (ψ : κ → MvPolynomial τ' K)
    (A : Set (σ' → K)) (B : Set (τ' → K)) (r : ℕ) :
    obstruction (blockCode φ ψ) (prodSet A B) r =
      ⨆ i ∈ Finset.range (r + 1),
        Ideal.map (rename Sum.inl) (obstruction φ A i) *
          Ideal.map (rename Sum.inr) (obstruction ψ B (r - i)) := by
  rw [obstruction, encode_blockCode_image, vanishingIdeal_editChain_prodSet]
  rw [Ideal.map_iSup]
  refine iSup_congr fun i => ?_
  rw [Ideal.map_iSup]
  refine iSup_congr fun _ => ?_
  rw [Ideal.map_mul, obstruction, obstruction, map_map_algHom, map_map_algHom,
    map_map_algHom, map_map_algHom, aeval_blockCode_comp_inl, aeval_blockCode_comp_inr]

end Edits

end Nightfall.Composition
