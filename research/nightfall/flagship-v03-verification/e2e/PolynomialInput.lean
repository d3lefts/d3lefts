import PowerBasisDiscriminant
import SplitCosets
import PolynomialSignatureBridge
import Mathlib.Algebra.MvPolynomial.Eval

open scoped BigOperators NumberField
open NumberField Module Real Finset
namespace Nightfall.Flagship

variable {K D J : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype D] [DecidableEq D] [Fintype J]

/-- The union of the actual supports of the input polynomials. This is a
    finite set of exponent vectors, not an assumed presentation by blocks. -/
def systemTerms (P : J → MvPolynomial D K) : Finset (D →₀ ℕ) :=
  Finset.univ.biUnion (fun j => (P j).support)

def systemCoefficient (P : J → MvPolynomial D K) (j : J) (i : systemTerms P) : K :=
  (P j).coeff i.val

def systemExponent (P : J → MvPolynomial D K) (i : systemTerms P) (d : D) : ℕ :=
  i.val d

theorem eval_systemTerms (P : J → MvPolynomial D K) (j : J) (x : D → K) :
    MvPolynomial.eval x (P j) =
      ∑ i : systemTerms P, systemCoefficient P j i * affineMonomial (systemExponent P) x i := by
  classical
  let f : (D →₀ ℕ) → K := fun i => (P j).coeff i * ∏ d : D, x d ^ i d
  have hf (i : D →₀ ℕ) : i.prod (fun d n => x d ^ n) = ∏ d : D, x d ^ i d := by
    unfold Finsupp.prod
    apply Finset.prod_subset (Finset.subset_univ _)
    intro d _ hd
    simp [Finsupp.notMem_support_iff.mp hd]
  have he : MvPolynomial.eval x (P j) = ∑ i ∈ (P j).support, f i := by
    conv_lhs => rw [(P j).as_sum]
    simp only [map_sum,MvPolynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro i _
    rw [hf]
  have hs : (P j).support ⊆ systemTerms P := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
  rw [he]
  calc
    _ = ∑ i ∈ systemTerms P, f i := by
      apply Finset.sum_subset hs
      intro i _ hi
      change (P j).coeff i * _ = 0
      rw [MvPolynomial.notMem_support_iff.mp hi,zero_mul]
    _ = ∑ i : systemTerms P, f i := (Finset.sum_coe_sort (systemTerms P) f).symm
    _ = _ := rfl

/-- Exact rational power-basis coefficients form the input representation.
    All quantities in this threshold are natural-number arithmetic. -/
def polynomialThreshold (degree : ℕ) (c : Fin degree → ℤ)
    (P : J → MvPolynomial D K)
    (r : J → systemTerms P → Fin degree → ℚ) : ℕ :=
  effectiveThreshold degree (systemTerms P).card (discMajorant degree (cauchyB c))
    (fun j i => coordinateHeight (cauchyB c) (r j i))

theorem polynomialThreshold_pos (degree : ℕ) (c : Fin degree → ℤ)
    (P : J → MvPolynomial D K)
    (r : J → systemTerms P → Fin degree → ℚ) :
    0 < polynomialThreshold degree c P r :=
  effectiveThreshold_pos _ _ _ _

/-- Fresh endpoint for arbitrary affine polynomials rather than a tuple
    already expressed in coefficient rows, with a computed threshold. -/
theorem affine_system_computed_capture (pb : PowerBasis ℚ K)
    (c : Fin pb.dim → ℤ)
    (hc : pb.gen^pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen^i.val = 0)
    (P : J → MvPolynomial D K)
    (r : J → systemTerms P → Fin pb.dim → ℚ)
    (hr : ∀ j i, systemCoefficient P j i = ∑ d : Fin pb.dim, (r j i d : K) * pb.gen^d.val)
    (x : D → K) (n : ℕ) (hn : polynomialThreshold pb.dim c P r ≤ n) :
    (∀ j, MvPolynomial.eval (fun d => x d ^ n) (P j) = 0) ↔
      affineBinomialLocus (rootTable K) (systemCoefficient P)
        (affineMonomial (systemExponent P) (fun d => x d ^ n)) := by
  classical
  have hθ := powerBasis_generator_height_le pb c hc
  have hH (j : J) (i : systemTerms P) :
      absLogHeight₁ (systemCoefficient P j i) ≤ coordinateHeight (cauchyB c) (r j i) := by
    rw [hr]
    exact coordinateHeight_sound _ pb.gen hθ _
  have hn' : effectiveThreshold (finrank ℚ K) (Fintype.card (systemTerms P))
      (discMajorant pb.dim (cauchyB c))
      (fun j i => coordinateHeight (cauchyB c) (r j i)) ≤ n := by
    rw [PowerBasis.finrank pb,Fintype.card_coe]
    exact hn
  simp only [eval_systemTerms]
  exact computed_affine_capture (systemCoefficient P) (systemExponent P)
    _ hH _ (computed_discr_bound pb c hc) x n hn'

/-- Root list derived from the finite trace box, with explicit coefficient
    bounds derived from the monic relation. -/
noncomputable def computedRootTable (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ) : Finset K :=
  Nightfall.FiniteClassification.boundedTorsionFilter
    (Nightfall.FiniteClassification.traceCandidates pb.basis
      (fun i => (pb.dim : ℤ) * (cauchyB c : ℤ)^i.val))

theorem computedRootTable_eq_rootTable (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen^pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen^i.val = 0) :
    computedRootTable pb c = rootTable K := by
  classical
  have hI := Nightfall.FiniteClassification.generator_integral_from_monic_relation c pb.gen hc
  have hnorm (σ : K →ₐ[ℚ] ℂ) : ‖σ pb.gen‖ ≤ (cauchyB c : ℝ) := by
    refine Nightfall.FiniteClassification.monic_relation_norm_le pb.dim_pos c (σ pb.gen) ?_
      (cauchyB c : ℝ) (by exact_mod_cast cauchyB_pos c) (cauchyB_dominates pb.dim_pos c)
    simpa only [map_add,map_sum,map_mul,map_pow,map_zero,map_intCast] using congrArg σ hc
  ext z
  unfold computedRootTable
  rw [Nightfall.FiniteClassification.mem_traceTorsionFilter_iff,mem_rootTable]
  · exact ⟨numberField_torsion_power z, fun h =>
      isOfFinOrder_iff_pow_eq_one.mpr ⟨_,NumberField.Units.torsionOrder_pos K,h⟩⟩
  · intro i
    rw [pb.basis_eq_pow]
    exact hI.pow _
  · intro i σ
    rw [pb.basis_eq_pow,map_pow,norm_pow,PowerBasis.finrank,Int.cast_mul,Int.cast_pow,
      Int.cast_natCast,Int.cast_natCast]
    gcongr
    exact hnorm σ

/-- The threshold and the root list in the affine endpoint now both come
    from exact power-basis input data. -/
theorem affine_system_computed_roots_capture (pb : PowerBasis ℚ K)
    (c : Fin pb.dim → ℤ)
    (hc : pb.gen^pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen^i.val = 0)
    (P : J → MvPolynomial D K)
    (r : J → systemTerms P → Fin pb.dim → ℚ)
    (hr : ∀ j i, systemCoefficient P j i = ∑ d : Fin pb.dim, (r j i d : K) * pb.gen^d.val)
    (x : D → K) (n : ℕ) (hn : polynomialThreshold pb.dim c P r ≤ n) :
    (∀ j, MvPolynomial.eval (fun d => x d ^ n) (P j) = 0) ↔
      affineBinomialLocus (computedRootTable pb c) (systemCoefficient P)
        (affineMonomial (systemExponent P) (fun d => x d ^ n)) := by
  rw [computedRootTable_eq_rootTable pb c hc]
  exact affine_system_computed_capture pb c hc P r hr x n hn

#print axioms eval_systemTerms
#print axioms affine_system_computed_capture
#print axioms computedRootTable_eq_rootTable
#print axioms affine_system_computed_roots_capture
end Nightfall.Flagship
