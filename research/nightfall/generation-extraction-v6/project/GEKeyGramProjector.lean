import GEKeyGramTest

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

def constantCoordProjector (j0 : V) : Matrix V V ℂ :=
  Matrix.diagonal (fun j => if j = j0 then 1 else 0)

theorem constant_coordinate_projector_compl (j0 : V) :
    ((1 : Matrix V V ℂ) - constantCoordProjector j0).PosSemidef := by
  rw [← Matrix.diagonal_one, constantCoordProjector, Matrix.diagonal_sub]
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  by_cases hi : i = j0 <;> simp [hi]

theorem constant_projector_kronecker (i0 : U) (j0 : V) :
    constantCoordProjector i0 ⊗ₖ constantCoordProjector j0 =
      constantCoordProjector (i0,j0) := by
  apply Matrix.ext
  intro x y
  by_cases hxy : x = y
  · subst y
    have hp : x = (i0,j0) ↔ x.1 = i0 ∧ x.2 = j0 := Prod.ext_iff
    by_cases hi : x.1 = i0 <;> by_cases hj : x.2 = j0 <;>
      simp [constantCoordProjector, Matrix.kronecker_apply, Matrix.diagonal_apply, hp, hi, hj]
  · by_cases h1 : x.1 = y.1
    · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
      simp [constantCoordProjector, Matrix.kronecker_apply, Matrix.diagonal_apply, hxy, h2]
    · simp [constantCoordProjector, Matrix.kronecker_apply, Matrix.diagonal_apply, hxy, h1]

/-- When a coefficient at the constant direction vanishes, the cap acts as
scalar contraction on the entire coefficient vector. -/
theorem centered_gram_cap_mulVec (j0 : V) (c : ℝ) (y : V → ℂ) (hy : y j0 = 0) :
    centeredGramBound (constantCoordProjector j0) c *ᵥ y = c • y := by
  have hp : constantCoordProjector j0 *ᵥ y = 0 := by
    funext j
    rw [constantCoordProjector, Matrix.mulVec_diagonal]
    by_cases hj : j = j0 <;> simp [hj,hy]
  rw [centeredGramBound, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, hp, sub_zero, zero_add]

/-- A centered PSD cap implies the squared operator bound on every centered
coordinate vector, in the actual weighted-trace energy normalization. -/
theorem centered_energy_of_gram_psd (M : Matrix U V ℂ) (j0 : V) (c : ℝ)
    (h : (centeredGramBound (constantCoordProjector j0) c -
      M.conjTranspose * M).PosSemidef) (y : V → ℂ) (hy : y j0 = 0) :
    coordinateEnergy (M *ᵥ y) ≤ c * coordinateEnergy y := by
  have hnon := (RCLike.nonneg_iff.mp (h.dotProduct_mulVec_nonneg y)).1
  rw [RCLike.re_eq_complex_re, Matrix.sub_mulVec, dotProduct_sub,
    Complex.sub_re, centered_gram_cap_mulVec j0 c y hy,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star] at hnon
  have hsm : star y ⬝ᵥ (c • y) = (c : ℂ) * (star y ⬝ᵥ y) := by
    change star y ⬝ᵥ ((c : ℂ) • y) = _
    rw [dotProduct_smul, smul_eq_mul]
  rw [hsm, Complex.mul_re] at hnon
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnon
  exact sub_nonneg.mp hnon
end
end Nightfall.GEv6.FullRank
