import GSPPhysicalCPTP

namespace Nightfall.GSP.Manuscript.MatrixBridge
open scoped BigOperators InnerProductSpace
open Nightfall.GSP.Quantum

noncomputable section
variable {U V W P R : Type}
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W]

/-- Tensor coordinates in any chosen ordering of the joint basis. -/
def tensorCoordinates (e : U × V ≃ W) :
    ProductPreparation (EuclideanSpace ℂ U) (EuclideanSpace ℂ V) (EuclideanSpace ℂ W) where
  tensor := fun x y => WithLp.toLp 2 (fun w => x (e.symm w).1 * y (e.symm w).2)
  inner_tensor := by
    intro u v r s
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change star (u (e.symm (e (i,j))).1 * r (e.symm (e (i,j))).2) *
      (v (e.symm (e (i,j))).1 * s (e.symm (e (i,j))).2) =
      (star (u i) * v i) * (star (r j) * s j)
    simp only [Equiv.symm_apply_apply, star_mul]
    ring

/-- Coordinate tensoring of reconstructed pure-column ensembles agrees
with the product density at every joint-basis matrix entry. -/
theorem tensor_ensemble_matrix [Fintype P] [Fintype R] (e : U × V ≃ W)
    (u : P → EuclideanSpace ℂ U) (v : R → EuclideanSpace ℂ V) :
    ensembleMatrix (productEnsemble (tensorCoordinates e) u v) =
      Matrix.of (fun i j =>
        ensembleMatrix u (e.symm i).1 (e.symm j).1 *
        ensembleMatrix v (e.symm i).2 (e.symm j).2) := by
  ext i j
  simp only [ensembleMatrix, Matrix.sum_apply, Matrix.of_apply, outer,
    productEnsemble, tensorCoordinates]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [WithLp.ofLp_toLp, star_mul]
  ring

end
end Nightfall.GSP.Manuscript.MatrixBridge
