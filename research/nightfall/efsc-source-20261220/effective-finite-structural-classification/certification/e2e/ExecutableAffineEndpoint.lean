import ExecutableSupport
import CosetConsequences
import PowerBasisDiscriminant
import ClosedBinomialLocus
import FrozenCollisionEndpoint

open scoped BigOperators NumberField
open Module NumberField Height Nightfall.FiniteClassification
namespace Nightfall.Flagship

variable {K J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype J]

def presentationCoefficient {m : ℕ} (pb : PowerBasis ℚ K)
    (r : J → Fin m → Fin pb.dim → ℚ) (j : J) (i : Fin m) : K :=
  ∑ k : Fin pb.dim, (r j i k : K) * pb.gen ^ k.val

noncomputable def presentationPolynomial {m d : ℕ} (pb : PowerBasis ℚ K)
    (r : J → Fin m → Fin pb.dim → ℚ) (α : Fin m → Fin d → ℕ) (j : J) :
    MvPolynomial (Fin d) K :=
  ∑ i : Fin m, MvPolynomial.C (presentationCoefficient pb r j i) * plainMonomial (α i)

theorem eval_presentationPolynomial {m d : ℕ} (pb : PowerBasis ℚ K)
    (r : J → Fin m → Fin pb.dim → ℚ) (α : Fin m → Fin d → ℕ) (j : J) (x : Fin d → K) :
    MvPolynomial.eval x (presentationPolynomial pb r α j) =
      ∑ i : Fin m, presentationCoefficient pb r j i * affineMonomial α x i := by
  simp [presentationPolynomial, eval_plainMonomial, affineMonomial]

/-- The finite indexed presentation imposes no restriction on polynomial
    inputs: use the union of their actual supports in the chosen coordinates. -/
theorem all_polynomials_have_rows {d : ℕ} (pb : PowerBasis ℚ K) (P : J → MvPolynomial (Fin d) K) :
    ∃ (m : ℕ) (r : J → Fin m → Fin pb.dim → ℚ) (α : Fin m → Fin d → ℕ),
      ∀ j, presentationPolynomial pb r α j = P j := by
  classical
  let m := (systemTerms P).card
  let e : Fin m ≃ systemTerms P := (Fintype.equivFinOfCardEq
    (Fintype.card_coe (systemTerms P))).symm
  let α : Fin m → Fin d → ℕ := fun i => (e i).val
  let r : J → Fin m → Fin pb.dim → ℚ := fun j i => coefficientCoordinates pb P j (e i)
  refine ⟨m,r,α,?_⟩
  intro j
  have hcoef (i : Fin m) :
      presentationCoefficient pb r j i = systemCoefficient P j (e i) :=
    (coefficientCoordinates_sound pb P j (e i)).symm
  have hexp (i : Fin m) : Finsupp.equivFunOnFinite.symm (α i) = (e i).val :=
    Finsupp.equivFunOnFinite.symm_apply_apply _
  unfold presentationPolynomial
  simp only [hcoef,plainMonomial,hexp,MvPolynomial.C_mul_monomial,mul_one]
  let f (i : Fin d →₀ ℕ) := MvPolynomial.monomial i ((P j).coeff i)
  change (∑ i : Fin m, f (e i).val) = _
  rw [e.sum_comp (fun i : systemTerms P => f i.val), Finset.sum_coe_sort]
  calc
    _ = ∑ i ∈ (P j).support, f i := by
      symm
      apply Finset.sum_subset
      · intro i hi
        exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
      · intro i _ hi
        simp [f, MvPolynomial.notMem_support_iff.mp hi]
    _ = _ := (P j).as_sum.symm

def presentationThreshold {m : ℕ} (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (r : J → Fin m → Fin pb.dim → ℚ) : ℕ :=
  effectiveThreshold pb.dim m (discMajorant pb.dim (cauchyB c))
    (fun j i => coordinateHeight (cauchyB c) (r j i))

theorem presentationRoots_eq_rootTable (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0) :
    presentationRoots pb c = rootTable K := by
  ext z
  rw [mem_presentationRoots pb c hc, mem_rootTable]

/-- All high-powered affine solutions, from concrete polynomial and field
    presentations: the cutoff and pick of chart are computed, using no
    oracle for an integer normal form or roots of unity. -/
theorem executable_affine_all_inputs {m d : ℕ}
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (r : J → Fin m → Fin pb.dim → ℚ) (α : Fin m → Fin d → ℕ)
    (x : Fin d → K) (n : ℕ) (hn : presentationThreshold pb c r ≤ n) :
    (∀ j, ∑ i : Fin m, presentationCoefficient pb r j i *
        affineMonomial α (fun k => x k ^ n) i = 0) ↔
    ∃ p ∈ executableSupportedCatalogue pb c (presentationCoefficient pb r) α
        (coordinateSupport x),
      (fun k => ((supportedUnits x (indexOf (coordinateSupport x) k) ^ n : Kˣ) : K)) ∈
        p.points := by
  let H := fun j i => coordinateHeight (cauchyB c) (r j i)
  let a := presentationCoefficient pb r
  have hh (j : J) (i : Fin m) : absLogHeight₁ (a j i) ≤ H j i :=
    coordinateHeight_sound _ _ (powerBasis_generator_height_le pb c hc) _
  have hn' : effectiveThreshold (finrank ℚ K) (Fintype.card (Fin m))
      (discMajorant pb.dim (cauchyB c)) H ≤ n := by
    rw [PowerBasis.finrank pb, Fintype.card_fin]
    exact hn
  rw [computed_affine_capture a α H hh _ (computed_discr_bound pb c hc) x n hn']
  rw [← presentationRoots_eq_rootTable pb c hc]
  have hpos : 0 < n := (effectiveThreshold_pos pb.dim m
    (discMajorant pb.dim (cauchyB c)) H).trans_le hn
  have hx : (fun k => x k ^ n) = assembleSupport (coordinateSupport x)
      (fun k => supportedUnits x k ^ n) := by
    have he := assemble_supportedUnits x
    conv_lhs => rw [← he]
    funext k
    by_cases hk : k ∈ coordinateSupport x
    · simp [assembleSupport, hk]
    · simp [assembleSupport, hk, zero_pow hpos.ne']
  rw [hx]
  exact executableSupportedCatalogue_exact pb c hc a α (coordinateSupport x)
    (fun k => supportedUnits x k ^ n)

/-- The exact executable all-input endpoint applied to an arbitrary
    finite affine polynomial system, with its row presentation recovered
    from the actual finite monomial supports. -/
theorem executable_arbitrary_affine {d : ℕ}
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (P : J → MvPolynomial (Fin d) K) :
    ∃ (m : ℕ) (r : J → Fin m → Fin pb.dim → ℚ) (α : Fin m → Fin d → ℕ),
      (∀ j, presentationPolynomial pb r α j = P j) ∧
      ∀ (x : Fin d → K) (n : ℕ), presentationThreshold pb c r ≤ n →
        ((∀ j, MvPolynomial.eval (fun i => x i ^ n) (P j) = 0) ↔
          ∃ p ∈ executableSupportedCatalogue pb c (presentationCoefficient pb r) α
              (coordinateSupport x),
            (fun k => ((supportedUnits x (indexOf (coordinateSupport x) k) ^ n : Kˣ) : K)) ∈
              p.points) := by
  obtain ⟨m,r,α,hP⟩ := all_polynomials_have_rows pb P
  refine ⟨m,r,α,hP,?_⟩
  intro x n hn
  simp only [← hP, eval_presentationPolynomial]
  exact executable_affine_all_inputs pb c hc r α x n hn

#print axioms executable_arbitrary_affine
#print axioms executable_affine_all_inputs
end Nightfall.Flagship
