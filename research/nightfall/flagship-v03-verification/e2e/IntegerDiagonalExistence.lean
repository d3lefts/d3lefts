import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Logic.Equiv.Set
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Nightfall.FiniteClassification
open Module LinearMap

variable {R M N ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A section of the free image gives a direct product decomposition
    of a linear map's domain into its image and kernel. -/
def imageKernelEquiv (f : M →ₗ[R] N) (g : f.range →ₗ[R] M)
    (hg : ∀ a, f (g a) = (a : N)) : M ≃ₗ[R] f.range × f.ker where
  toFun x := ⟨f.rangeRestrict x, ⟨x - g (f.rangeRestrict x), by
    simp [LinearMap.mem_ker, hg]⟩⟩
  invFun w := g w.1 + w.2
  left_inv x := by
    change g (f.rangeRestrict x) + (x - g (f.rangeRestrict x)) = x
    abel
  right_inv w := by
    have h : f.rangeRestrict (g w.1 + w.2) = w.1 := by
      apply Subtype.ext
      change f (g w.1 + w.2) = (w.1 : N)
      rw [map_add, hg, LinearMap.mem_ker.mp w.2.property, add_zero]
    apply Prod.ext h
    apply Subtype.ext
    change g w.1 + (w.2 : M) - g (f.rangeRestrict (g w.1 + w.2)) = w.2
    rw [h]
    abel
  map_add' x y := by
    apply Prod.ext (map_add f.rangeRestrict x y)
    apply Subtype.ext
    change x+y - g (f.rangeRestrict (x+y)) =
      (x - g (f.rangeRestrict x)) + (y - g (f.rangeRestrict y))
    simp only [map_add]
    abel
  map_smul' n x := by
    simp only [RingHom.id_apply]
    apply Prod.ext (f.rangeRestrict.map_smul n x)
    apply Subtype.ext
    change n • x - g (f.rangeRestrict (n • x)) = n • (x - g (f.rangeRestrict x))
    simp only [map_smul, smul_sub]

/-- Arbitrary finite free integer linear maps admit common-pivot
    diagonal bases, including rectangular and rank-zero cases. -/
theorem exists_integer_diagonal_bases [IsDomain R] [IsPrincipalIdealRing R] [Finite ι] [Finite κ]
    (bM : Basis ι R M) (bN : Basis κ R N) (f : M →ₗ[R] N) :
    ∃ (r k : ℕ) (b : Basis (Fin r ⊕ Fin k) R M) (c : Basis κ R N)
      (p : Fin r ↪ κ) (a : Fin r → R),
      (∀ i, a i ≠ 0) ∧
      (∀ i, f (b (.inl i)) = a i • c (p i)) ∧
      (∀ j, f (b (.inr j)) = 0) := by
  classical
  let s := f.range.smithNormalForm bN
  let r := s.1
  let t := s.2
  obtain ⟨k, ⟨bk⟩⟩ := Submodule.nonempty_basis_of_pid bM f.ker
  choose x hx using fun i : Fin r => (t.bN i).property
  let g : f.range →ₗ[R] M := t.bN.constr R x
  have hg (a : f.range) : f (g a) = (a : N) := by
    have he : f.comp g = f.range.subtype := by
      apply t.bN.ext
      intro i
      simpa [g] using hx i
    exact congrFun (congrArg (fun u : f.range →ₗ[R] N => (u : f.range → N)) he) a
  let e := imageKernelEquiv f g hg
  refine ⟨r,k,(t.bN.prod bk).map e.symm,t.bM,t.f,t.a,?_,?_,?_⟩
  · intro i hi
    have hh := t.snf i
    rw [hi, zero_smul] at hh
    exact t.bN.ne_zero i (Subtype.ext hh)
  · intro i
    change f (g ((t.bN.prod bk (.inl i)).1) + ((t.bN.prod bk (.inl i)).2 : M)) = _
    simp only [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, Submodule.coe_zero,
      add_zero, hg]
    exact t.snf i
  · intro j
    change f (g ((t.bN.prod bk (.inr j)).1) + ((t.bN.prod bk (.inr j)).2 : M)) = _
    simp only [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, map_zero, zero_add]
    exact LinearMap.mem_ker.mp (bk j).property

#print axioms exists_integer_diagonal_bases
end Nightfall.FiniteClassification

section MatrixCertificate
open scoped Matrix
namespace Nightfall.FiniteClassification

open Module LinearMap

theorem toMatrix_change_inverse {P Q X : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] [AddCommGroup X] [Module ℤ X]
    (p : Basis P ℤ X) (q : Basis Q ℤ X) :
    LinearMap.toMatrix q p LinearMap.id *
      LinearMap.toMatrix p q LinearMap.id = 1 := by
  rw [← LinearMap.toMatrix_comp p q p, LinearMap.id_comp, LinearMap.toMatrix_id]

/-- Every rectangular integer matrix has a certificate consisting only
    of finite reindexings, four integer matrices, and positive pivots. -/
theorem integer_matrix_diagonal_certificate {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (A : Matrix M N ℤ) :
    ∃ r k z : ℕ, ∃ er : Fin r ⊕ Fin z ≃ M, ∃ ec : Fin r ⊕ Fin k ≃ N,
    ∃ (d : Fin r → ℕ) (U Ui : Matrix (Fin r ⊕ Fin z) (Fin r ⊕ Fin z) ℤ)
      (V Vi : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℤ),
      (∀ i, 0 < d i) ∧ Ui * U = 1 ∧ V * Vi = 1 ∧
      (U * Matrix.of (fun i j => A (er i) (ec j))) * V =
        (fun i j => match i,j with
          | Sum.inl i, Sum.inl j => if i = j then (d i : ℤ) else 0
          | _,_ => 0) := by
  classical
  let f := Matrix.toLin' A
  obtain ⟨r,k,b,c,p,a,ha,hb,hk⟩ :=
    exists_integer_diagonal_bases (Pi.basisFun ℤ N) (Pi.basisFun ℤ M) f
  let w : (Fin r ⊕ Fin k) → ℤˣ := Sum.elim
    (fun i => if a i < 0 then -1 else 1) (fun _ => 1)
  let b' := b.unitsSMul w
  let Z := ((Set.range p)ᶜ : Set M)
  let z := Fintype.card Z
  let er : Fin r ⊕ Fin z ≃ M :=
    (Equiv.sumCongr (Equiv.ofInjective p p.injective) (Fintype.equivFin Z).symm).trans
      (Equiv.Set.sumCompl (Set.range p))
  let ec : Fin r ⊕ Fin k ≃ N := b.indexEquiv (Pi.basisFun ℤ N)
  let c' := c.reindex er.symm
  let c0 := (Pi.basisFun ℤ M).reindex er.symm
  let b0 := (Pi.basisFun ℤ N).reindex ec.symm
  let d (i : Fin r) := (a i).natAbs
  let U := LinearMap.toMatrix c0 c' LinearMap.id
  let Ui := LinearMap.toMatrix c' c0 LinearMap.id
  let V := LinearMap.toMatrix b' b0 LinearMap.id
  let Vi := LinearMap.toMatrix b0 b' LinearMap.id
  have hA : LinearMap.toMatrix b0 c0 f = Matrix.of (fun i j => A (er i) (ec j)) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, b0,c0, Basis.reindex_apply, Basis.repr_reindex,
      Equiv.symm_symm, Finsupp.equivMapDomain_apply]
    rw [← LinearMap.toMatrix_apply]
    simp [f]
  have hdiag : (U * LinearMap.toMatrix b0 c0 f) * V =
      LinearMap.toMatrix b' c' f := by
    dsimp only [U,V]
    rw [← LinearMap.toMatrix_comp b0 c0 c', LinearMap.id_comp,
      ← LinearMap.toMatrix_comp b' b0 c', LinearMap.comp_id]
  refine ⟨r,k,z,er,ec,d,U,Ui,V,Vi,fun i => Int.natAbs_pos.mpr (ha i),
    toMatrix_change_inverse c0 c', toMatrix_change_inverse b0 b',?_⟩
  rw [← hA, hdiag]
  have her (i : Fin r) : er (.inl i) = p i := rfl
  have hb' (i : Fin r) : f (b' (.inl i)) = (d i : ℤ) • c' (.inl i) := by
    rw [Basis.unitsSMul_apply]
    change f (((w (.inl i) : ℤˣ) : ℤ) • b (.inl i)) = _
    rw [map_smul, hb, smul_smul]
    simp only [c',Basis.reindex_apply,Equiv.symm_symm,her]
    by_cases h : a i < 0
    · have ha' : ((a i).natAbs : ℤ) = -(a i) := by omega
      simp [w,h,d,ha']
    · have ha' : ((a i).natAbs : ℤ) = a i := by omega
      simp [w,h,d,ha']
  have hk' (i : Fin k) : f (b' (.inr i)) = 0 := by
    rw [Basis.unitsSMul_apply]
    change f (((w (.inr i) : ℤˣ) : ℤ) • b (.inr i)) = _
    rw [map_smul,hk,smul_zero]
  ext (i|i) (j|j)
  · rw [LinearMap.toMatrix_apply, hb', map_smul, Basis.repr_self]
    by_cases h : i = j <;> simp [h, Ne.symm]
  · simp [LinearMap.toMatrix_apply, hk']
  · rw [LinearMap.toMatrix_apply, hb', map_smul, Basis.repr_self]
    simp
  · simp [LinearMap.toMatrix_apply, hk']

#print axioms integer_matrix_diagonal_certificate
end Nightfall.FiniteClassification
end MatrixCertificate
