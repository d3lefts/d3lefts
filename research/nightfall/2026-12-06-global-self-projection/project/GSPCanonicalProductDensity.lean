import GSPMatrixConverses

namespace Nightfall.GSP.Manuscript.MatrixBridge
open scoped BigOperators InnerProductSpace Matrix ComplexOrder MatrixOrder
open Nightfall.GSP.Linear Nightfall.GSP.Predictive
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
variable {U : I → Type} [∀ i,Fintype (U i)] [∀ i,DecidableEq (U i)]

/-- Tensor product density in the actual joint product-index basis. -/
def productMatrix (p : (i : I) → Matrix (U i) (U i) ℂ) :
    Matrix (Plant U) (Plant U) ℂ := Matrix.of (fun a b => ∏ i,p i (a i) (b i))

theorem productMatrix_trace (p : (i : I) → Matrix (U i) (U i) ℂ) :
    (productMatrix p).trace = ∏ i,(p i).trace := by
  unfold Matrix.trace productMatrix
  change (∑ x : Plant U, ∏ i,p i (x i) (x i)) = ∏ i,∑ a,p i a a
  rw [← Fintype.piFinset_univ]
  exact (Finset.prod_univ_sum (fun i => (Finset.univ : Finset (U i))) (fun i a => p i a a)).symm

theorem productMatrix_psd (p : (i : I) → Matrix (U i) (U i) ℂ)
    (hp : ∀ i,(p i).PosSemidef) : (productMatrix p).PosSemidef := by
  let q := fun i => (hp i).isHermitian.cfc Real.sqrt
  let B := productMatrix q
  have h (i : I) : q i * (q i)ᴴ = p i := by
    rw [(hp i).cfc_sqrt_isHermitian.eq]
    exact (hp i).cfc_sqrt_mul_self
  have he : B * Bᴴ = productMatrix p := by
    ext a b
    rw [Matrix.mul_apply]
    have hx (z : Plant U) :
        B a z * Bᴴ z b = ∏ i,q i (a i) (z i) * star (q i (b i) (z i)) := by
      change (∏ i,q i (a i) (z i)) * star (∏ i,q i (b i) (z i)) = _
      rw [star_prod,← Finset.prod_mul_distrib]
    simp_rw [hx]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun i => (Finset.univ : Finset (U i)))
      (fun i z => q i (a i) z * star (q i (b i) z))]
    change (∏ i,∑ z,q i (a i) z * star (q i (b i) z)) = ∏ i,p i (a i) (b i)
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun C : Matrix (U i) (U i) ℂ => C (a i) (b i)) (h i)
  rw [← he]
  simpa using Matrix.posSemidef_conjTranspose_mul_self Bᴴ

section Construct
variable {X : I → Type}

abbrev RestBasis (i : I) := (j : {j : I // j ≠ i}) → U j.1

/-- All node/rest witnesses of the quantum lower bound are produced
from the individual normalized local densities by actual tensoring. -/
def canonicalMatrixProductPlant (p : ∀ i,X i → Matrix (U i) (U i) ℂ)
    (hp : ∀ i x,(p i x).PosSemidef) (ht : ∀ i x,(p i x).trace = 1) :
    MatrixProductPlant (X := X) (U := U) (R := RestBasis (U := U)) (J := Plant U) where
  e := fun i => (Equiv.piSplitAt i U).symm
  localDensity := p
  remainder := fun i x => productMatrix (I := {j : I // j ≠ i}) (fun j => p j.1 (x j.1))
  joint := fun x => productMatrix (fun i => p i (x i))
  localPSD := hp
  restPSD := fun i x => productMatrix_psd _ (fun j => hp j.1 (x j.1))
  jointPSD := fun x => productMatrix_psd _ (fun i => hp i (x i))
  localTrace := ht
  restTrace := by
    intro i x
    rw [productMatrix_trace]
    simp [ht]
  restConst := by
    intro i x y he
    congr 1
    funext j
    rw [he j.1 j.2]
  cut := by
    intro i x
    ext a b
    change (∏ j,p j (x j) (a j) (b j)) =
      p i (x i) (a i) (b i) *
        ∏ j : {j : I // j ≠ i}, p j.1 (x j.1) (a j.1) (b j.1)
    have hs : (∏ j ∈ (Finset.univ : Finset I).erase i,p j (x j) (a j) (b j)) =
        ∏ j : {j : I // j ≠ i}, p j.1 (x j.1) (a j.1) (b j.1) :=
      Finset.prod_subtype _ (fun j => by simp) _
    rw [← hs]
    exact (Finset.mul_prod_erase Finset.univ (fun j => p j (x j) (a j) (b j)) (Finset.mem_univ i)).symm

end Construct
end
end Nightfall.GSP.Manuscript.MatrixBridge
