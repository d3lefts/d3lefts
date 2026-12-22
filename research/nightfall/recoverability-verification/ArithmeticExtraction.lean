import FrozenFlagship
import Nightfall.SymbolicRows
import Nightfall.VerifiedCatalogue
import Mathlib.Data.Nat.GCD.Basic

open scoped BigOperators NumberField
open Module NumberField Nightfall.Flagship Nightfall.PoweredClosure
namespace Nightfall.Recoverability

variable {K D I J A : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype I] [DecidableEq I]
  [Fintype J]

/-- The actual arithmetic input, with fixed slots and computable height
    bounds from the number-field presentation. -/
theorem fixed_rows_capture (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (a : J → I → K) (α : I → D ⊕ D → ℕ)
    (x : D ⊕ D → K) (n : ℕ)
    (hn : effectiveThreshold (finrank ℚ K) (Fintype.card I)
      (discMajorant pb.dim (cauchyB c))
      (fun j i => coordinateHeight (cauchyB c) (pb.basis.repr (a j i))) ≤ n) :
    (∀ j, ∑ i, a j i * affineMonomial α (fun d => x d ^ n) i = 0) ↔
      affineBinomialLocus (rootTable K) a
        (affineMonomial α (fun d => x d ^ n)) := by
  apply computed_affine_capture a α
    (fun j i => coordinateHeight (cauchyB c) (pb.basis.repr (a j i))) _
    (discMajorant pb.dim (cauchyB c)) (computed_discr_bound pb c hc) x n hn
  intro j i
  have hrep : a j i = ∑ d : Fin pb.dim,
      (pb.basis.repr (a j i) d : K) * pb.gen ^ d.val := by
    calc
      _ = ∑ d : Fin pb.dim, (pb.basis.repr (a j i) d) • pb.basis d :=
        (pb.basis.sum_repr (a j i)).symm
      _ = _ := by simp only [pb.basis_eq_pow, Algebra.smul_def] <;> rfl
  calc
    absLogHeight₁ (a j i) = absLogHeight₁
        (∑ d : Fin pb.dim, (pb.basis.repr (a j i) d : K) * pb.gen ^ d.val) :=
      congrArg absLogHeight₁ hrep
    _ ≤ _ := coordinateHeight_sound _ _ (powerBasis_generator_height_le pb c hc) _

theorem progression_coprime (M q : ℕ) : (M*q+1).Coprime q :=
  (Nat.coprime_mul_right_add_left 1 q M).mpr (by simp)

/-- Instantiates the locally checked finite-template deduction with EFSC.
    This file is kept out of the Mathlib-only target until the pinned
    external arithmetic dependency can be rebuilt. -/
theorem efsc_parameter_extraction
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (P : J → MvPolynomial D (MvPolynomial A K)) (z : A → K) :
    (∀ n : ℕ, 0 < n → ¬ Function.Injective
      (fun x : D → K => fun j => MvPolynomial.eval
        (fun d => x d ^ n) (specialize P z j))) ↔
    parameterBad P (rootTable K) z := by
  classical
  let q := NumberField.Units.torsionOrder K
  have hq : 0 < q := NumberField.Units.torsionOrder_pos K
  let a : J → collisionSlots P → K := fun j i =>
    MvPolynomial.eval z ((collisionPolynomial P j).coeff i.val)
  let α : collisionSlots P → D ⊕ D → ℕ := fun i d => i.val d
  let F : (D → K) → J → K := fun x j => MvPolynomial.eval x (specialize P z j)
  rw [parameterBad_iff]
  refine finite_template_deduction F α a (rootTable K) q
    (specialization_rows P z) ?_ ?_ ?_ ?_
  · intro r hr
    exact (mem_rootTable r).mp hr
  · intro M
    exact field_pow_injective_of_coprime q (M*q+1) (by omega)
      (progression_coprime M q) numberField_torsion_annihilates
  · let N := effectiveThreshold (finrank ℚ K) (Fintype.card (collisionSlots P))
      (discMajorant pb.dim (cauchyB c))
      (fun j i => coordinateHeight (cauchyB c) (pb.basis.repr (a j i)))
    refine ⟨N,?_⟩
    intro x y hxy
    have hN : N ≤ N*q+1 := by
      have hp : N ≤ N*q := by simpa using Nat.mul_le_mul_left N hq
      omega
    let X := fun d => x d^(N*q+1)
    let Y := fun d => y d^(N*q+1)
    have hxy' : F X = F Y := hxy
    have hrows := (specialization_rows P z X Y).mp hxy'
    have he : (fun d => (Sum.elim x y d)^(N*q+1)) = Sum.elim X Y := by
      funext d
      cases d <;> rfl
    have hcap := (fixed_rows_capture pb c hc a α (Sum.elim x y) (N*q+1) hN).mp
      (by rw [he]; exact hrows)
    rw [he] at hcap
    unfold affineBinomialLocus binomialLocus at hcap
    obtain ⟨L,hL,hv⟩ := hcap
    refine ⟨⟨activeTerms (affineMonomial α (Sum.elim X Y)),L⟩,rfl,hv,?_⟩
    exact (Finset.mem_filter.mp hL).2
  · rcases polynomial_injectivity_dichotomy pb c hc (specialize P z) with h | h
    · left
      intro n hn hi
      obtain ⟨x,y,hne,he⟩ := h n hn
      exact hne (hi he)
    · right
      let N := polynomialThreshold pb.dim c (polynomialCollisionSystem (specialize P z))
        (coefficientCoordinates pb (polynomialCollisionSystem (specialize P z)))
      refine ⟨N,?_⟩
      have hN : N ≤ N*q+1 := by
        have hp : N ≤ N*q := by simpa using Nat.mul_le_mul_left N hq
        omega
      exact (h (N*q+1) (by omega) hN).mpr (progression_coprime N q)

/-- For the real-embedded number-field sector, the finite catalogue's
    admissibility tests are all rational; its coefficient equations
    remain exactly in the original number field. -/
theorem efsc_parameter_extraction_real
    (emb : K →+* ℝ)
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (P : J → MvPolynomial D (MvPolynomial A K)) (z : A → K) :
    (∀ n : ℕ, 0 < n → ¬ Function.Injective
      (fun x : D → K => fun j => MvPolynomial.eval
        (fun d => x d ^ n) (specialize P z j))) ↔
    ∃ L : PhaseTemplate (collisionSlots P) signedRoots,
      labelAdmissible (fun (i : collisionSlots P) d => i.val d) signedRoots L ∧
      rationalLabelZero (fun j (i : collisionSlots P) =>
        MvPolynomial.eval z ((collisionPolynomial P j).coeff i.val)) signedRoots L := by
  classical
  let q := NumberField.Units.torsionOrder K
  have hq : 0 < q := NumberField.Units.torsionOrder_pos K
  have hneg : (-1 : K)^q=1 := numberField_torsion_annihilates (-1 : K)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by norm_num⟩)
  let e := signedRootEquiv emb q hq hneg (rootTable K) mem_rootTable
  exact (efsc_parameter_extraction pb c hc P z).trans
    (parameterBad_rational_catalogue emb P (rootTable K) e
      (signedRootEquiv_value emb q hq hneg (rootTable K) mem_rootTable) z)

/-- End-to-end verified Boolean endpoint for persistent noninjectivity
    of a polynomial family over a real-embedded number field. Invalid
    certificate data return none; both accepted Boolean outcomes are exact. -/
theorem efsc_parameter_extraction_checked
    (emb : K →+* ℝ)
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (P : J → MvPolynomial D (MvPolynomial A K)) (z : A → K)
    (data : (L : PhaseTemplate (collisionSlots P) signedRoots) → SupportKernelData (D := D) L)
    (v : Bool)
    (hv : verifiedCatalogue (fun (i : collisionSlots P) d => i.val d)
      (fun j (i : collisionSlots P) => MvPolynomial.eval z ((collisionPolynomial P j).coeff i.val))
      data = some v) :
    v = true ↔
    ∀ n : ℕ, 0 < n → ¬ Function.Injective
      (fun x : D → K => fun j => MvPolynomial.eval
        (fun d => x d ^ n) (specialize P z j)) := by
  classical
  exact (verifiedCatalogue_correct _ _ data v hv).trans
    (efsc_parameter_extraction_real emb pb c hc P z).symm

#print axioms efsc_parameter_extraction
#print axioms efsc_parameter_extraction_real
#print axioms efsc_parameter_extraction_checked

end Nightfall.Recoverability
