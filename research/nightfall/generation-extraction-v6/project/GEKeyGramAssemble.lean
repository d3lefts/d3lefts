import GEKeyGramProjector

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

def excludeConstant (j0 : V) (y : V → ℂ) : V → ℂ :=
  fun j => if j = j0 then 0 else y j

theorem coordinate_energy_split (j0 : V) (y : V → ℂ) :
    coordinateEnergy y = ((star (y j0)) * y j0).re +
      coordinateEnergy (excludeConstant j0 y) := by
  have h (j : V) : star (y j) * y j =
      (if j = j0 then star (y j0) * y j0 else 0) +
        star (excludeConstant j0 y j) * excludeConstant j0 y j := by
    by_cases hj : j = j0
    · subst j
      simp [excludeConstant]
    · simp [excludeConstant, hj]
  simp only [coordinateEnergy, dotProduct, Pi.star_apply]
  have he : (∑ j, star (y j) * y j) =
      ∑ j, (if j = j0 then star (y j0) * y j0 else 0) +
        star (excludeConstant j0 y j) * excludeConstant j0 y j :=
    Finset.sum_congr rfl (fun i _ => h i)
  rw [he, Finset.sum_add_distrib, Complex.add_re]
  simp

theorem cross_mulVec_exclude (M : Matrix U V ℂ) (i0 : U) (j0 : V)
    (hrow : ∀ j, M i0 j = if j = j0 then 1 else 0)
    (hcol : ∀ i, M i j0 = if i = i0 then 1 else 0) (y : V → ℂ) :
    M *ᵥ excludeConstant j0 y = excludeConstant i0 (M *ᵥ y) := by
  funext i
  by_cases hi : i = i0
  · subst i
    have h := cross_mulVec_centered M i0 j0 hrow (excludeConstant j0 y)
      (by simp [excludeConstant])
    simpa [excludeConstant] using h
  · simp only [excludeConstant, if_neg hi]
    change (∑ j, M i j * (if j = j0 then 0 else y j)) = ∑ j, M i j * y j
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = j0
    · subst j
      simp [hcol,hi]
    · simp [hj]

theorem cross_mulVec_constant (M : Matrix U V ℂ) (i0 : U) (j0 : V)
    (hrow : ∀ j, M i0 j = if j = j0 then 1 else 0) (y : V → ℂ) :
    (M *ᵥ y) i0 = y j0 := by
  change (∑ j, M i0 j * y j) = _
  simp [hrow]

theorem centered_gram_cap_real_form (j0 : V) (c : ℝ) (y : V → ℂ) :
    (star y ⬝ᵥ (centeredGramBound (constantCoordProjector j0) c *ᵥ y)).re =
      (star (y j0) * y j0).re + c * coordinateEnergy (excludeConstant j0 y) := by
  let P : Matrix V V ℂ := constantCoordProjector j0
  have hp (j : V) : (P *ᵥ y) j = if j = j0 then y j0 else 0 := by
    change (Matrix.diagonal (fun k => if k = j0 then (1 : ℂ) else 0) *ᵥ y) j = _
    rw [Matrix.mulVec_diagonal]
    by_cases hj : j = j0 <;> simp [hj]
  have hcomp : ((1 : Matrix V V ℂ)-P) *ᵥ y = excludeConstant j0 y := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    funext j
    change y j - (P *ᵥ y) j = _
    rw [hp]
    by_cases hj : j = j0 <;> simp [hj, excludeConstant]
  have hs : (star y ⬝ᵥ (P *ᵥ y)) = star (y j0) * y j0 := by
    unfold dotProduct
    simp_rw [hp, Pi.star_apply, mul_ite, mul_zero]
    simp
  have hE : star y ⬝ᵥ excludeConstant j0 y =
      star (excludeConstant j0 y) ⬝ᵥ excludeConstant j0 y := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply]
    by_cases hj : j = j0 <;> simp [excludeConstant,hj]
  change (star y ⬝ᵥ (centeredGramBound P c *ᵥ y)).re = _
  rw [centeredGramBound, Matrix.add_mulVec, Matrix.smul_mulVec, hcomp,
    dotProduct_add, Complex.add_re, hs, dotProduct_smul, hE]
  change _ + (((c : ℂ) * (star (excludeConstant j0 y) ⬝ᵥ excludeConstant j0 y))).re = _
  simp [Complex.mul_re, coordinateEnergy]

/-- Complete the centered-coordinate contraction with the identity action on
constants, obtaining the genuine positive semidefinite matrix gap. -/
theorem centered_gram_psd_of_centered_energy (M : Matrix U V ℂ)
    (i0 : U) (j0 : V)
    (hrow : ∀ j, M i0 j = if j = j0 then 1 else 0)
    (hcol : ∀ i, M i j0 = if i = i0 then 1 else 0)
    (c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ y : V → ℂ, y j0 = 0 →
      coordinateEnergy (M *ᵥ y) ≤ c * coordinateEnergy y) :
    (centeredGramBound (constantCoordProjector j0) c -
       M.conjTranspose * M).PosSemidef := by
  have hP : (constantCoordProjector j0 : Matrix V V ℂ).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (by intro j; by_cases h : j = j0 <;> simp [h])
  have hC : (centeredGramBound (constantCoordProjector j0) c).PosSemidef :=
    hP.add ((constant_coordinate_projector_compl j0).smul hc)
  have hG : (M.conjTranspose * M).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self M
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hC.isHermitian.sub hG.isHermitian)
    (fun y => ?_)
  have hc' := RCLike.nonneg_iff.mp (hC.dotProduct_mulVec_nonneg y)
  have hg' := RCLike.nonneg_iff.mp (hG.dotProduct_mulVec_nonneg y)
  refine RCLike.nonneg_iff.mpr ⟨?_, ?_⟩
  · rw [RCLike.re_eq_complex_re, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re,
        centered_gram_cap_real_form, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star]
    change 0 ≤ _ - coordinateEnergy (M *ᵥ y)
    rw [coordinate_energy_split i0 (M *ᵥ y), cross_mulVec_constant M i0 j0 hrow,
      ← cross_mulVec_exclude M i0 j0 hrow hcol]
    have h := hbound (excludeConstant j0 y) (by simp [excludeConstant])
    linarith
  · rw [RCLike.im_eq_complex_im, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im,
      ← RCLike.im_eq_complex_im, ← RCLike.im_eq_complex_im, hc'.2, hg'.2, sub_zero]
end
end Nightfall.GEv6.FullRank
