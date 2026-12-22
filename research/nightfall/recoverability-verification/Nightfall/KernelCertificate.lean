import Nightfall.Admissibility
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

open scoped BigOperators
namespace Nightfall.Recoverability

/-- General exact-complex splitting. This is the linear certificate
    behind verifying a claimed basis of a rational kernel. -/
theorem linear_kernel_split {U V W : Type*}
    [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (A : V →ₗ[ℚ] W) (B : U →ₗ[ℚ] V)
    (h : LinearMap.range B = LinearMap.ker A) :
    ∃ (C : V →ₗ[ℚ] U) (D : W →ₗ[ℚ] V),
      ∀ v, B (C v) + D (A v) = v := by
  classical
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let p := A.range.subtype.leftInverse
  let D := s.comp p
  have hp (v : A.range) : p (v : W) = v :=
    LinearMap.leftInverse_apply_of_inj A.range.ker_subtype v
  have hDA (v : V) : A (D (A v)) = A v := by
    have he : p (A v) = A.rangeRestrict v := hp (A.rangeRestrict v)
    have hs' := LinearMap.ext_iff.mp hs (A.rangeRestrict v)
    change A.rangeRestrict (s (A.rangeRestrict v)) = A.rangeRestrict v at hs'
    change A (s (p (A v))) = A v
    rw [he]
    exact congrArg (fun w : A.range => w.val) hs'
  let E : V →ₗ[ℚ] V := LinearMap.id - D.comp A
  have hE (v : V) : E v ∈ B.range := by
    rw [h,LinearMap.mem_ker]
    change A (v-D (A v))=0
    rw [map_sub,hDA,sub_self]
  let E' := E.codRestrict B.range hE
  obtain ⟨t,ht⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  refine ⟨t.comp E',D,?_⟩
  intro v
  have ht' := LinearMap.ext_iff.mp ht (E' v)
  change B.rangeRestrict (t (E' v)) = E' v at ht'
  have hB : B (t (E' v)) = E v := congrArg (fun w : B.range => w.val) ht'
  change B (t (E' v)) + D (A v) = v
  rw [hB]
  change v-D (A v)+D (A v)=v
  abel

variable {I J B : Type*} [Fintype I] [Fintype J] [Fintype B] [DecidableEq I]

/-- Entrywise rational matrix certificate. All its equalities are finite
    and exact: A B=0 and B C+D A=Id. -/
def KernelCertificate (A : J → I → ℤ) (b : B → I → ℤ)
    (c : B → I → ℚ) (d : I → J → ℚ) : Prop :=
  (∀ j k, ∑ i, A j i * b k i = 0) ∧
  ∀ i l, (∑ k, (b k i : ℚ) * c k l) +
    (∑ j, d i j * (A j l : ℚ)) = if i=l then 1 else 0

theorem kernel_certificate_sound (A : J → I → ℤ) (b : B → I → ℤ)
    (c : B → I → ℚ) (d : I → J → ℚ) (h : KernelCertificate A b c d) :
    (∀ k, rowKernel A (b k)) ∧
      ∀ v : I → ℚ, rowKernel A v → ∃ f : B → ℚ,
        ∀ i, v i = ∑ k, f k * (b k i : ℚ) := by
  classical
  refine ⟨?_,?_⟩
  · intro k j
    simpa [zsmul_eq_mul] using h.1 j k
  · intro v hv
    refine ⟨fun k => ∑ l, c k l*v l,?_⟩
    intro i
    have hsum := congrArg (fun a : I → ℚ => ∑ l, a l*v l) (funext (h.2 i))
    have hR : ∑ l : I, (if i=l then (1:ℚ) else 0)*v l = v i := by
      simp [ite_mul,Finset.sum_ite_eq]
    rw [hR] at hsum
    simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul] at hsum
    have hzero (j : J) : ∑ l, (A j l : ℚ)*v l=0 := by
      simpa [zsmul_eq_mul] using hv j
    have hd0 : ∑ l : I, ∑ j : J, d i j * (A j l : ℚ) * v l = 0 := by
      rw [Finset.sum_comm]
      have he (j : J) : ∑ l : I, d i j * (A j l : ℚ) * v l =
          d i j * ∑ l, (A j l : ℚ)*v l := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      simp [he,hzero]
    rw [hd0,add_zero,Finset.sum_comm] at hsum
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- The certificate and direction search together are an executable
    complete test once a valid matrix decomposition is supplied. -/
def checkKernelCertificate [DecidableEq J] [DecidableEq B]
    (A : J → I → ℤ) (b : B → I → ℤ)
    (c : B → I → ℚ) (d : I → J → ℚ) : Bool :=
  decide ((∀ j k, ∑ i, A j i * b k i = 0) ∧
    ∀ i l, (∑ k, (b k i : ℚ) * c k l) +
      (∑ j, d i j * (A j l : ℚ)) = if i=l then 1 else 0)

theorem checkKernelCertificate_iff [DecidableEq J] [DecidableEq B]
    (A : J → I → ℤ) (b : B → I → ℤ) (c : B → I → ℚ) (d : I → J → ℚ) :
    checkKernelCertificate A b c d = true ↔ KernelCertificate A b c d := by
  simp [checkKernelCertificate,KernelCertificate]

theorem checked_direction_search_iff [DecidableEq J] [DecidableEq B]
    (A : J → I → ℤ) (η : J → ℚ) (hη : ∀ j, η j = -1 ∨ η j = 1)
    (b : B → I → ℤ) (c : B → I → ℚ) (d : I → J → ℚ)
    (h : checkKernelCertificate A b c d = true) (p q : I) :
    checkLaurentDirection A η b p q = true ↔
      ∃ x : I → ℝ, (∀ i, x i ≠ 0) ∧
        laurentRows A (fun j => (η j : ℝ)) x ∧ x p ≠ x q := by
  obtain ⟨hb,hspan⟩ := kernel_certificate_sound A b c d
    ((checkKernelCertificate_iff A b c d).mp h)
  exact checkLaurentDirection_iff A η hη b hb hspan p q

/-- Matrix rows as an exact rational linear map. -/
def rationalLinearRows {P Q : Type*} [Fintype P]
    (a : Q → P → ℚ) : (P → ℚ) →ₗ[ℚ] (Q → ℚ) where
  toFun v j := ∑ i, a j i*v i
  map_add' x y := by funext j; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem linear_on_pi_basis {P Q : Type*} [Fintype P] [DecidableEq P]
    (F : (P → ℚ) →ₗ[ℚ] (Q → ℚ)) (v : P → ℚ) (q : Q) :
    F v q = ∑ i, v i * F (Pi.single i 1) q := by
  classical
  have h : (∑ i : P, v i • Pi.single i (1:ℚ)) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  conv_lhs => rw [← h]
  simp [Finset.sum_apply]

/-- Completeness of the finite matrix certificate: every genuine spanning
    list of integer kernel vectors admits exact rational C,D matrices,
    so the executable check does not introduce a stronger premise. -/
theorem kernel_certificate_complete [DecidableEq J]
    (A : J → I → ℤ) (b : B → I → ℤ)
    (hb : ∀ k, rowKernel A (b k))
    (hspan : ∀ v : I → ℚ, rowKernel A v → ∃ f : B → ℚ,
      ∀ i, v i=∑ k, f k*(b k i : ℚ)) :
    ∃ (c : B → I → ℚ) (d : I → J → ℚ), KernelCertificate A b c d := by
  classical
  let Al := rationalLinearRows (fun j i => (A j i : ℚ))
  let Bl := rationalLinearRows (fun i k => (b k i : ℚ))
  have hker (v : I → ℚ) : v ∈ LinearMap.ker Al ↔ rowKernel A v := by
    rw [LinearMap.mem_ker,funext_iff]
    simp [Al,rationalLinearRows,rowKernel,zsmul_eq_mul]
  have hAB : LinearMap.range Bl = LinearMap.ker Al := by
    ext v
    rw [hker]
    constructor
    · rintro ⟨w,rfl⟩
      have hkb (k : B) : rowKernel A (fun i => (b k i : ℚ)) := by
        intro j
        have he : ∑ i, A j i * b k i = 0 := by simpa [zsmul_eq_mul] using hb k j
        have he' : ∑ i, (A j i : ℚ)*(b k i : ℚ)=0 := by exact_mod_cast he
        simpa [zsmul_eq_mul] using he'
      have hmem : (∑ k : B, w k • (fun i => (b k i : ℚ))) ∈ rationalRowSubmodule A :=
        (rationalRowSubmodule A).sum_mem fun k _ => (rationalRowSubmodule A).smul_mem (w k) (hkb k)
      have he : Bl w = ∑ k : B, w k • (fun i => (b k i : ℚ)) := by
        funext i
        simp [Bl,rationalLinearRows,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
      rw [he]
      exact hmem
    · intro hv
      obtain ⟨w,hw⟩ := hspan v hv
      refine ⟨w,?_⟩
      funext i
      change ∑ k, (b k i : ℚ)*w k=v i
      rw [hw i]
      apply Finset.sum_congr rfl
      intro k _
      ring
  obtain ⟨C,D,hCD⟩ := linear_kernel_split Al Bl hAB
  let c := fun k l => C (Pi.single l 1) k
  let d := fun i j => D (Pi.single j 1) i
  refine ⟨c,d,?_,?_⟩
  · intro j k
    simpa [zsmul_eq_mul] using hb k j
  · intro i l
    have he := congrFun (hCD (Pi.single l 1)) i
    have hAl : Al (Pi.single l 1) = fun j => (A j l : ℚ) := by
      funext j
      simp [Al,rationalLinearRows,Pi.single_apply,mul_ite]
    have hD : D (Al (Pi.single l 1)) i = ∑ j, d i j*(A j l : ℚ) := by
      rw [linear_on_pi_basis,hAl]
      apply Finset.sum_congr rfl
      intro j _
      simp [d,mul_comm]
    change (∑ k, (b k i : ℚ)*c k l)+ D (Al (Pi.single l 1)) i = (Pi.single l 1 : I → ℚ) i at he
    rw [hD] at he
    simpa [Pi.single_apply,eq_comm] using he

/-- Existence of a checkable integer-kernel list with its rational
    reconstruction certificate for every finite integer row system. -/
theorem exists_checked_kernel_certificate [DecidableEq J] (A : J → I → ℤ) :
    ∃ n : ℕ, ∃ (b : Fin n → I → ℤ) (c : Fin n → I → ℚ) (d : I → J → ℚ),
      checkKernelCertificate A b c d = true := by
  obtain ⟨n,b,hb,hspan⟩ := exists_integer_kernel_spanning_list A
  obtain ⟨c,d,h⟩ := kernel_certificate_complete A b hb hspan
  exact ⟨n,b,c,d,(checkKernelCertificate_iff A b c d).mpr h⟩

end Nightfall.Recoverability
