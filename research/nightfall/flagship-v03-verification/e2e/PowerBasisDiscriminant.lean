import EffectiveThreshold
import Mathlib.RingTheory.Discriminant
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

open scoped BigOperators NumberField
open NumberField Module Real Matrix
namespace Nightfall.Flagship

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

/-- The field discriminant divides the integral power-basis discriminant.
    We only need its absolute-value inequality. -/
theorem abs_discr_le_powerBasis (pb : PowerBasis ℚ K)
    (hgen : IsIntegral ℤ pb.gen) :
    |(discr K : ℚ)| ≤ |Algebra.discr ℚ pb.basis| := by
  classical
  let b₀ := integralBasis K
  let e := b₀.indexEquiv pb.basis
  let b : Basis (Fin pb.dim) ℚ K := b₀.reindex e
  let M := b.toMatrix pb.basis
  have hInt (i j : Fin pb.dim) : IsIntegral ℤ (M i j) := by
    let z : 𝓞 K := ⟨pb.basis j, by rw [pb.basis_eq_pow]; exact hgen.pow _⟩
    change IsIntegral ℤ (b.repr (algebraMap (𝓞 K) K z) i)
    rw [Basis.repr_reindex_apply, NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det hInt)
  have hdisc : Algebra.discr ℚ pb.basis = M.det^2 * (discr K : ℚ) := by
    rw [← b.toMatrix_map_vecMul pb.basis, Algebra.discr_of_matrix_vecMul]
    congr 1
    rw [show (b : Fin pb.dim → K) = b₀ ∘ e.symm from Basis.coe_reindex b₀ e,
      Algebra.discr_reindex, ← NumberField.coe_discr]
  have hd0 : d ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hd
    have hn := Algebra.discr_not_zero_of_basis ℚ pb.basis
    exact hn (by rw [hdisc, ← hd, zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul])
  have hd1 : (1 : ℚ) ≤ |M.det| := by
    rw [← hd]
    change (1 : ℚ) ≤ |(d : ℚ)|
    exact_mod_cast (Int.one_le_abs hd0)
  rw [hdisc, abs_mul, abs_pow]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hd1)

/-- A deliberately loose, computable discriminant bound using only the
    number-field degree and the integral Cauchy root bound. -/
def discMajorant (degree B : ℕ) : ℕ := (((2*B)^2)^degree)^degree

/-- Product bound on the power-basis discriminant using the actual
    embeddings. The exponent is oversized to cover all ordered pairs. -/
theorem powerBasis_discr_majorant (pb : PowerBasis ℚ K) (B : ℕ)
    (hB : 0 < B) (hroot : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ pb.gen‖ ≤ B) :
    |(Algebra.discr ℚ pb.basis : ℝ)| ≤ (discMajorant pb.dim B : ℝ) := by
  classical
  let e : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, AlgHom.card]
      exact (PowerBasis.finrank pb).symm)
  have hd := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  have hdiff (i j : Fin pb.dim) : ‖e j pb.gen - e i pb.gen‖ ≤ 2 * (B : ℝ) := by
    calc
      _ ≤ ‖e j pb.gen‖ + ‖e i pb.gen‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hroot (e j),hroot (e i)]
  have hbase : (1 : ℝ) ≤ (2 * (B : ℝ))^2 := by
    have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
    nlinarith
  have hnorm : ‖(algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis))‖ ≤
      ((((2 : ℝ)*B)^2)^pb.dim)^pb.dim := by
    rw [hd, norm_prod]
    simp_rw [norm_prod, norm_pow]
    calc
      _ ≤ ∏ i : Fin pb.dim, ∏ _j ∈ Finset.Ioi i, (2 * (B : ℝ))^2 := by
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro i _
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => by
          gcongr; exact hdiff i j)
      _ ≤ ∏ _i : Fin pb.dim, ((2 * (B : ℝ))^2)^pb.dim := by
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro i _
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ hbase (by simpa using (Finset.card_le_univ (Finset.Ioi i)))
      _ = _ := by simp [Finset.prod_const]
  have hnorm' : |(Algebra.discr ℚ pb.basis : ℝ)| ≤
      ((((2 : ℝ)*B)^2)^pb.dim)^pb.dim := by
    simpa [Complex.norm_ratCast] using hnorm
  simpa [discMajorant] using hnorm'

theorem computed_discr_bound (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen^pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen^i.val = 0) :
    Real.log |(discr K : ℝ)| ≤ (discMajorant pb.dim (cauchyB c) : ℝ) := by
  have hg := Nightfall.FiniteClassification.generator_integral_from_monic_relation c pb.gen hc
  have hroot (σ : K →ₐ[ℚ] ℂ) : ‖σ pb.gen‖ ≤ (cauchyB c : ℝ) := by
    refine Nightfall.FiniteClassification.monic_relation_norm_le pb.dim_pos c (σ pb.gen) ?_
      (cauchyB c : ℝ) (by exact_mod_cast cauchyB_pos c) (cauchyB_dominates pb.dim_pos c)
    simpa only [map_add,map_sum,map_mul,map_pow,map_zero,map_intCast] using congrArg σ hc
  have hd := abs_discr_le_powerBasis pb hg
  have hd' : |(discr K : ℝ)| ≤ |(Algebra.discr ℚ pb.basis : ℝ)| := by exact_mod_cast hd
  exact (Real.log_le_self (abs_nonneg _)).trans
    (hd'.trans (powerBasis_discr_majorant pb _ (cauchyB_pos c) hroot))

#print axioms abs_discr_le_powerBasis
#print axioms computed_discr_bound
end Nightfall.Flagship
