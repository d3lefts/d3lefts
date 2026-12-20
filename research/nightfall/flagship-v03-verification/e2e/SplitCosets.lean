import EffectiveThreshold
import IntegerMatrixTransport
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Pi

open scoped BigOperators
open Module
namespace Nightfall.Flagship

variable {K D J : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype D] [DecidableEq D] [Fintype J]

/-- Characters of the split torus are integral exponent vectors. A torus
    point is equivalently a linear map from its character lattice to Kˣ,
    with the target written additively. -/
abbrev TorusCharacterPoint (D K : Type) [Field K] :=
  (D → ℤ) →ₗ[ℤ] Additive Kˣ

def rowLattice (A : J → D → ℤ) : Submodule ℤ (D → ℤ) :=
  Submodule.span ℤ (Set.range A)

noncomputable def torusPoint (x : D → Kˣ) : TorusCharacterPoint D K :=
  (Pi.basisFun ℤ D).constr ℤ (fun i => Additive.ofMul (x i))

theorem torusPoint_apply (x : D → Kˣ) (v : D → ℤ) :
    torusPoint x v = ∑ i : D, v i • Additive.ofMul (x i) := by
  classical
  simp [torusPoint, Basis.constr_apply_fintype]

theorem torusPoint_surjective : Function.Surjective (torusPoint (D := D) (K := K)) := by
  intro p
  refine ⟨fun i => (p ((Pi.basisFun ℤ D) i)).toMul, ?_⟩
  exact (Pi.basisFun ℤ D).constr_self ℤ p

/-- The q-annihilated subgroup of the character values. -/
def torsionSubmodule (q : ℕ) : Submodule ℤ (Additive Kˣ) where
  carrier := {a | q • a = 0}
  zero_mem' := nsmul_zero q
  add_mem' := by
    intro a b ha hb
    change q • (a + b) = 0
    rw [nsmul_add, ha, hb, add_zero]
  smul_mem' := by
    intro n a ha
    change q • a = 0 at ha
    change q • (n • a) = 0
    rw [← natCast_zsmul] at ha ⊢
    rw [smul_comm, ha, smul_zero]

/-- The actual number-field torsion exponent annihilates any element
    annihilated by a nonzero integer. This is the saturation step. -/
theorem numberField_torsion_saturation (x : Additive Kˣ) (m : ℤ)
    (hm : m ≠ 0) (hx : m • x = 0) :
    NumberField.Units.torsionOrder K • x = 0 := by
  have hfin : IsOfFinAddOrder x := isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨m,hm,hx⟩
  obtain ⟨n, hn, he⟩ := hfin.exists_nsmul_eq_zero
  have hp : (x.toMul : K)^n = 1 := by
    have hu := congrArg (fun a : Additive Kˣ => a.toMul) he
    change x.toMul ^ n = 1 at hu
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg (fun a : Kˣ => (a : K)) hu
  have hroot := numberField_torsion_power (x.toMul : K) (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hp⟩)
  apply Additive.toMul.injective
  apply Units.ext
  simpa using hroot

/-- Every row-lattice element of a torsion-valued solution is torsion.
    This uses the actual span of the rows, not an assumed diagonal form. -/
theorem row_values_torsion (A : J → D → ℤ)
    (p : TorusCharacterPoint D K) (q : ℕ)
    (hp : ∀ j, q • p (A j) = 0) :
    rowLattice A ≤ (torsionSubmodule (K := K) q).comap p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact hp j

/-- Data of one torsion translate of a coordinate subtorus in a unimodular
    character basis. The free coordinates are exactly D minus fixed. -/
structure SplitCoset (D K : Type) [Field K] where
  basis : Basis D ℤ (D → ℤ)
  fixed : Finset D
  phase : D → Additive Kˣ

def SplitCoset.Holds (C : SplitCoset D K) (p : TorusCharacterPoint D K) : Prop :=
  ∀ i ∈ C.fixed, p (C.basis i) = C.phase i

/-- A phase table must be complete for the actual torsion subgroup. -/
noncomputable def retainedCosets (A : J → D → ℤ) (b : J → Additive Kˣ)
    (B : Basis D ℤ (D → ℤ)) (S : Finset D)
    (T : Finset (Additive Kˣ)) : Finset (SplitCoset D K) := by
  classical
  exact (Finset.univ.filter (fun z : D → T =>
    ∀ j, (B.constr ℤ (fun i => (z i : Additive Kˣ))) (A j) = b j)).image
      (fun z => ⟨B,S,fun i => (z i : Additive Kˣ)⟩)

/-- Matching on the Smith-form constrained coordinates matches all rows.
    This implication is why row operations and their inverses need not
    be supplied by an external certificate. -/
theorem row_agreement_of_smith (A : J → D → ℤ)
    {r : ℕ} (snf : Basis.SmithNormalForm (rowLattice A) D r)
    (p p' : TorusCharacterPoint D K)
    (h : ∀ i : Fin r, p (snf.bM (snf.f i)) = p' (snf.bM (snf.f i))) :
    ∀ j, p (A j) = p' (A j) := by
  intro j
  have hm : A j ∈ rowLattice A := Submodule.subset_span (Set.mem_range_self j)
  calc
    p (A j) = ∑ i : D, snf.bM.repr (A j) i • p (snf.bM i) := by
      simp_rw [← map_smul]
      rw [← map_sum, snf.bM.sum_repr]
    _ = ∑ i : D, snf.bM.repr (A j) i • p' (snf.bM i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ Set.range snf.f
      · obtain ⟨k,rfl⟩ := hi
        rw [h k]
      · have hz := snf.repr_eq_zero_of_notMem_range ⟨A j,hm⟩ hi
        change snf.bM.repr (A j) i = 0 at hz
        rw [hz,zero_smul,zero_smul]
    _ = p' (A j) := by
      simp_rw [← map_smul]
      rw [← map_sum, snf.bM.sum_repr]

/-- Smith-normal-form decomposition of the exact binomial solution set
    into finitely many split cosets, including the empty solution case.
    The row lattice is built from the input, and Mathlib supplies its
    basis theorem over the integers; no diagonalization premise. -/
theorem binomial_split_coset_classification
    (A : J → D → ℤ) (b : J → Additive Kˣ)
    (hb : ∀ j, NumberField.Units.torsionOrder K • b j = 0)
    (T : Finset (Additive Kˣ))
    (hT : ∀ z, z ∈ T ↔ NumberField.Units.torsionOrder K • z = 0) :
    ∃ C : Finset (SplitCoset D K),
      (∀ c ∈ C, ∀ i, NumberField.Units.torsionOrder K • c.phase i = 0) ∧
      (∀ p : TorusCharacterPoint D K,
        (∀ j, p (A j) = b j) ↔ ∃ c ∈ C, c.Holds p) := by
  classical
  let L := rowLattice A
  let S := L.smithNormalForm (Pi.basisFun ℤ D)
  let snf := S.2
  let fixed : Finset D := Finset.univ.image snf.f
  have hfmem (i : Fin S.1) : snf.f i ∈ fixed := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let C := retainedCosets A b snf.bM fixed T
  refine ⟨C,?_,?_⟩
  · intro c hc i
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hc
    exact (hT _).mp (z i).property
  · intro p
    constructor
    · intro hp
      have hr (j : J) : NumberField.Units.torsionOrder K • p (A j) = 0 := by rw [hp j,hb j]
      have hL := row_values_torsion A p _ hr
      have ht (i : Fin S.1) : NumberField.Units.torsionOrder K • p (snf.bM (snf.f i)) = 0 := by
        have hx : NumberField.Units.torsionOrder K • p (snf.bN i : D → ℤ) = 0 :=
          hL (snf.bN i).property
        rw [snf.snf, map_smul] at hx
        have ha : snf.a i ≠ 0 := by
          intro hz
          have hzero : (snf.bN i : D → ℤ) = 0 := by rw [snf.snf,hz,zero_smul]
          exact snf.bN.ne_zero i (Subtype.ext hzero)
        apply numberField_torsion_saturation _ ((NumberField.Units.torsionOrder K : ℤ) * snf.a i)
        · exact mul_ne_zero (by exact_mod_cast NumberField.Units.torsionOrder_ne_zero K) ha
        · rw [mul_smul]
          simpa using hx
      let z : D → T := fun i => if hi : i ∈ fixed then
        ⟨p (snf.bM i), (hT _).mpr (by
          obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
          exact ht k)⟩
        else ⟨0,(hT _).mpr (nsmul_zero _)⟩
      let p' : TorusCharacterPoint D K := snf.bM.constr ℤ (fun i => (z i : Additive Kˣ))
      have hag (i : Fin S.1) : p (snf.bM (snf.f i)) = p' (snf.bM (snf.f i)) := by
        rw [Basis.constr_basis]
        simp [z,hfmem]
      have hp' (j : J) : p' (A j) = b j :=
        (row_agreement_of_smith A snf p p' hag j).symm.trans (hp j)
      refine ⟨⟨snf.bM,fixed,fun i => (z i : Additive Kˣ)⟩,?_,?_⟩
      · apply Finset.mem_image.mpr
        exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp'⟩,rfl⟩
      · intro i hi
        simp [z,hi]
    · rintro ⟨c,hc,hm⟩
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
      let p' : TorusCharacterPoint D K := snf.bM.constr ℤ (fun i => (z i : Additive Kˣ))
      have hag (i : Fin S.1) : p (snf.bM (snf.f i)) = p' (snf.bM (snf.f i)) := by
        rw [Basis.constr_basis]
        exact hm _ (hfmem i)
      intro j
      exact (row_agreement_of_smith A snf p p' hag j).trans ((Finset.mem_filter.mp hz).2 j)

#print axioms numberField_torsion_saturation
#print axioms binomial_split_coset_classification
end Nightfall.Flagship
