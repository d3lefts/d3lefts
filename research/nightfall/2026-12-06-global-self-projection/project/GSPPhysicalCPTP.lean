import GSPManuscriptQuantumEndpoints
import QICLean.Channel.KrausMap.KrausCPTP

namespace Nightfall.GSP.Manuscript.MatrixBridge
open scoped BigOperators InnerProductSpace Matrix ComplexOrder MatrixOrder
open Matrix Nightfall.GSP.Quantum

noncomputable section

variable {U V P : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- Every PSD matrix has a canonical finite pure-column ensemble. The
columns include their weights, and zero columns require no exception. -/
def psdColumn (D : Matrix U U ℂ) (hD : D.PosSemidef) (j : U) :
    EuclideanSpace ℂ U := WithLp.toLp 2 (fun i => hD.isHermitian.cfc Real.sqrt i j)

def outer (v : EuclideanSpace ℂ U) : Matrix U U ℂ :=
  Matrix.of (fun i j => v i * star (v j))

def ensembleMatrix [Fintype P] (v : P → EuclideanSpace ℂ U) : Matrix U U ℂ :=
  ∑ p, outer (v p)

theorem psd_column_reconstruction (D : Matrix U U ℂ) (hD : D.PosSemidef) :
    ensembleMatrix (psdColumn D hD) = D := by
  let R := hD.isHermitian.cfc Real.sqrt
  have hR : R.IsHermitian := hD.cfc_sqrt_isHermitian
  have he : R * R = D := hD.cfc_sqrt_mul_self
  suffices hmain : ensembleMatrix (psdColumn D hD) = R * R from hmain.trans he
  ext i k
  rw [Matrix.mul_apply,ensembleMatrix,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change R i j * star (R k j) = R i j * R j k
  have h := congrArg (fun M : Matrix U U ℂ => M j k) hR.eq
  change star (R k j) = R j k at h
  rw [h]

/-- A matrix Kraus family with a genuine trace-preserving resolution
becomes the manuscript's inner-product Kraus family. -/
def fromMatrices {E : Type} [Fintype E] (A : E → Matrix V U ℂ)
    (hA : ∑ e, (A e)ᴴ * A e = (1 : Matrix U U ℂ)) :
    KrausFamily (EuclideanSpace ℂ U) (EuclideanSpace ℂ V) E where
  op := fun e => Matrix.toEuclideanLin (A e)
  complete := by
    intro x y
    have h (e : E) : ⟪Matrix.toEuclideanLin (A e) x,
        Matrix.toEuclideanLin (A e) y⟫_ℂ =
        ⟪x, Matrix.toEuclideanLin ((A e)ᴴ * A e) y⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      congr 1
      apply PiLp.ext
      intro i
      change (((A e)ᴴ) *ᵥ ((A e) *ᵥ (fun j => y j))) i =
        (((A e)ᴴ * A e) *ᵥ (fun j => y j)) i
      rw [Matrix.mulVec_mulVec]
    simp_rw [h, ← inner_sum]
    congr 1
    apply PiLp.ext
    intro i
    let B := fun e => (A e)ᴴ * A e
    have haux (s : Finset E) :
        (∑ e ∈ s, Matrix.toEuclideanLin (B e) y) i =
          ∑ e ∈ s, (B e *ᵥ (fun j => y j)) i := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha,Finset.sum_insert ha]
        change (B a *ᵥ (fun j => y j)) i +
          (∑ e ∈ s, Matrix.toEuclideanLin (B e) y) i = _
        rw [ih]
    rw [haux,← Finset.sum_apply,← Matrix.sum_mulVec]
    change ((∑ e, (A e)ᴴ * A e) *ᵥ (fun j => y j)) i = y i
    rw [hA,Matrix.one_mulVec]

theorem matrix_cptp_has_kraus (T : Matrix U U ℂ →ₗ[ℂ] Matrix V V ℂ)
    (hT : IsKrausCPTP T) :
    ∃ (r : ℕ) (A : Fin r → Matrix V U ℂ)
      (K : KrausFamily (EuclideanSpace ℂ U) (EuclideanSpace ℂ V) (Fin r)),
      (∀ X, T X = ∑ e, A e * X * (A e)ᴴ) ∧
      (∀ e, K.op e = Matrix.toEuclideanLin (A e)) := by
  obtain ⟨r,A,hmap,hid⟩ := hT
  exact ⟨r,A,fromMatrices A hid,hmap,fun _ => rfl⟩

end
end Nightfall.GSP.Manuscript.MatrixBridge
