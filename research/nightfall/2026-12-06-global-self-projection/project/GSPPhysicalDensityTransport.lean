import GSPPhysicalTensor

namespace Nightfall.GSP.Manuscript.MatrixBridge
open scoped BigOperators InnerProductSpace Matrix
open Nightfall.GSP.Quantum

noncomputable section

variable {U V P Q E : Type}
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype P] [Fintype Q] [Fintype E]

theorem outer_mulvec (v z : EuclideanSpace ℂ U) (i : U) :
    (outer v *ᵥ (fun j => z j)) i = v i * inner ℂ v z := by
  simp only [Matrix.mulVec, dotProduct, outer, Matrix.of_apply,
    EuclideanSpace.inner_eq_star_dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change v i * star (v j) * z j = v i * (z j * star (v j))
  ring

theorem quadratic_ensemble_matrix (v : P → EuclideanSpace ℂ U)
    (z : EuclideanSpace ℂ U) :
    (dotProduct (fun i => star (z i))
      (ensembleMatrix v *ᵥ (fun i => z i))).re = densityQuadratic v z := by
  rw [ensembleMatrix, Matrix.sum_mulVec]
  unfold dotProduct densityQuadratic
  simp only [Finset.sum_apply, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [outer_mulvec]
  have h : (∑ i, (star (z i) * (v p i * inner ℂ (v p) z)).re) =
      ((inner ℂ z (v p)) * inner ℂ (v p) z).re := by
    have hx : inner ℂ z (v p) = ∑ i, v p i * star (z i) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    rw [hx,Finset.sum_mul,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  rw [h]
  have hconj : inner ℂ z (v p) = star (inner ℂ (v p) z) :=
    (inner_conj_symm z (v p)).symm
  rw [hconj]
  have hm : (star (inner ℂ (v p) z) * inner ℂ (v p) z).re =
      Complex.normSq (inner ℂ (v p) z) := by
    exact congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := inner ℂ (v p) z)).symm
  rw [hm]
  first | exact (Complex.sq_norm _).symm | exact (Complex.norm_mul_self_eq_normSq _).symm

theorem same_density_of_ensemble_matrix (v : P → EuclideanSpace ℂ U)
    (w : Q → EuclideanSpace ℂ U) (h : ensembleMatrix v = ensembleMatrix w) :
    SameDensity v w := by
  intro z
  rw [← quadratic_ensemble_matrix, ← quadratic_ensemble_matrix, h]

theorem outer_map (B : Matrix V U ℂ) (v : EuclideanSpace ℂ U) :
    outer (Matrix.toEuclideanLin B v) = B * outer v * Bᴴ := by
  ext i j
  have hleft (k : U) : (B * outer v) i k =
      (B *ᵥ (fun l => v l)) i * star (v k) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, outer, Matrix.of_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [Matrix.mul_apply]
  simp_rw [hleft, Matrix.conjTranspose_apply]
  change (B *ᵥ (fun l => v l)) i * star ((B *ᵥ (fun l => v l)) j) = _
  unfold Matrix.mulVec dotProduct
  rw [star_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [star_mul]
  ring

theorem channel_ensemble_matrix (B : E → Matrix V U ℂ)
    (hB : ∑ e, (B e)ᴴ * B e = (1 : Matrix U U ℂ))
    (v : P → EuclideanSpace ℂ U) :
    ensembleMatrix (outputEnsemble (fromMatrices B hB) v) =
      ∑ e, B e * ensembleMatrix v * (B e)ᴴ := by
  unfold ensembleMatrix
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  exact outer_map (B e) (v p)

end
end Nightfall.GSP.Manuscript.MatrixBridge
