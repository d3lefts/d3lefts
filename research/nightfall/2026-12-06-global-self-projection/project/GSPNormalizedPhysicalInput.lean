import GSPPhysicalDensityTransport
import GSPDependentKraus

namespace Nightfall.GSP.Manuscript.MatrixBridge
open scoped BigOperators InnerProductSpace Matrix ComplexOrder MatrixOrder
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Quantum

noncomputable section

section Coordinates
variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

theorem trace_outer (v : EuclideanSpace ℂ U) :
    (outer v).trace = (‖v‖ ^ 2 : ℝ) := by
  calc
    _ = inner ℂ v v := by
      simp [outer,Matrix.trace,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
    _ = _ := by
      push_cast
      exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v

theorem psd_column_normalized (D : Matrix U U ℂ) (hD : D.PosSemidef) (htr : D.trace = 1) :
    (∑ j, ‖psdColumn D hD j‖ ^ 2) = 1 := by
  have h := congrArg Matrix.trace (psd_column_reconstruction D hD)
  rw [htr] at h
  unfold ensembleMatrix at h
  rw [Matrix.trace_sum] at h
  simp_rw [trace_outer] at h
  exact_mod_cast h

structure ConcreteKraus (T : Matrix U U ℂ →ₗ[ℂ] Matrix V V ℂ) where
  count : ℕ
  op : Fin count → Matrix V U ℂ
  sum : ∀ X, T X = ∑ e, op e * X * (op e)ᴴ
  resolution : ∑ e, (op e)ᴴ * op e = (1 : Matrix U U ℂ)

def reify (T : Matrix U U ℂ →ₗ[ℂ] Matrix V V ℂ) (hT : IsKrausCPTP T) :
    ConcreteKraus T :=
  Classical.choice (by obtain ⟨r,A,ha,hi⟩ := hT; exact ⟨⟨r,A,ha,hi⟩⟩)

def ConcreteKraus.family {T : Matrix U U ℂ →ₗ[ℂ] Matrix V V ℂ}
    (C : ConcreteKraus T) :
    KrausFamily (EuclideanSpace ℂ U) (EuclideanSpace ℂ V) (Fin C.count) :=
  fromMatrices C.op C.resolution

theorem physical_output_ensemble {P Q : Type} [Fintype P] [Fintype Q]
    {T : Matrix U U ℂ →ₗ[ℂ] Matrix V V ℂ} (C : ConcreteKraus T)
    (p : P → EuclideanSpace ℂ U) (q : Q → EuclideanSpace ℂ V)
    (he : T (ensembleMatrix p) = ensembleMatrix q) :
    SameDensity (outputEnsemble C.family p) q := by
  apply same_density_of_ensemble_matrix
  rw [ConcreteKraus.family,channel_ensemble_matrix,← C.sum,he]

end Coordinates

section Product
variable {I Xs U R J : Type}
  [Fintype U] [DecidableEq U] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

/-- Literal consistency of a normalized local/rest PSD product in a
bipartition, including independent normalization and the actual joint
density. This is a coordinate convention, not an assumption of
orthogonality or an assumed evaluation of the channel. -/
theorem physical_split_encoding
    (e : U × R ≃ J) (a : Matrix U U ℂ) (b : Matrix R R ℂ)
    (D : Matrix J J ℂ)
    (ha : a.PosSemidef) (hb : b.PosSemidef) (hD : D.PosSemidef)
    (he : D = Matrix.of (fun i j => a (e.symm i).1 (e.symm j).1 * b (e.symm i).2 (e.symm j).2)) :
    SameDensity (psdColumn D hD)
      (productEnsemble (tensorCoordinates e) (psdColumn a ha) (psdColumn b hb)) := by
  apply same_density_of_ensemble_matrix
  rw [psd_column_reconstruction, tensor_ensemble_matrix, psd_column_reconstruction,
    psd_column_reconstruction, he]

end Product
end
end Nightfall.GSP.Manuscript.MatrixBridge
