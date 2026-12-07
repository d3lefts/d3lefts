import GSPNormalizedPhysicalInput

namespace Nightfall.GSP.Manuscript.MatrixBridge
open scoped BigOperators InnerProductSpace Matrix ComplexOrder MatrixOrder
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Quantum

noncomputable section

variable {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X U R : I → Type} {J O : Type}
  [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,FiniteDimensional K (X i)]
  [∀ i,Fintype (U i)] [∀ i,DecidableEq (U i)]
  [∀ i,Fintype (R i)] [∀ i,DecidableEq (R i)]
  [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

/-- Finite product density matrices in a joint basis, given in each
node/rest regrouping. The remaining factors contain no information
about changes to the omitted node. -/
structure MatrixProductPlant where
  e : ∀ i, (U i × R i) ≃ J
  localDensity : ∀ i, X i → Matrix (U i) (U i) ℂ
  remainder : ∀ i, Plant X → Matrix (R i) (R i) ℂ
  joint : Plant X → Matrix J J ℂ
  localPSD : ∀ i x,(localDensity i x).PosSemidef
  restPSD : ∀ i x,(remainder i x).PosSemidef
  jointPSD : ∀ x,(joint x).PosSemidef
  localTrace : ∀ i x,(localDensity i x).trace=1
  restTrace : ∀ i x,(remainder i x).trace=1
  restConst : ∀ i x y,(∀ j,j≠i → x j=y j) → remainder i x=remainder i y
  cut : ∀ i x,joint x = Matrix.of (fun a b =>
    localDensity i (x i) ((e i).symm a).1 ((e i).symm b).1 *
    remainder i x ((e i).symm a).2 ((e i).symm b).2)

variable (D : MatrixProductPlant (X := X) (U := U) (R := R) (J := J))

def localPrep : ∀ i,X i → U i → EuclideanSpace ℂ (U i) :=
  fun i x => psdColumn (D.localDensity i x) (D.localPSD i x)
def restPrep : ∀ i,Plant X → R i → EuclideanSpace ℂ (R i) :=
  fun i x => psdColumn (D.remainder i x) (D.restPSD i x)
def jointPrep : Plant X → J → EuclideanSpace ℂ J :=
  fun x => psdColumn (D.joint x) (D.jointPSD x)

theorem matrix_product_encoding :
    ProductEncoding (fun i => tensorCoordinates (D.e i))
      (localPrep D) (restPrep D) (jointPrep D) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i x
    exact psd_column_normalized _ _ (D.localTrace i x)
  · intro i x
    exact psd_column_normalized _ _ (D.restTrace i x)
  · intro i x y h
    unfold restPrep
    have hs (Q Q' : Matrix (R i) (R i) ℂ) (hQ : Q.PosSemidef)
        (hQ' : Q'.PosSemidef) (he : Q = Q') : psdColumn Q hQ = psdColumn Q' hQ' := by
      subst Q'
      rfl
    exact hs _ _ _ _ (D.restConst i x y h)
  · intro i x
    exact physical_split_encoding (D.e i) _ _ _ _ _ _ (D.cut i x)

theorem physical_strong_64 {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (off : A → Plant X)
    (read : Matrix J J ℂ →ₗ[ℂ] Matrix O O ℂ) (hread : IsKrausCPTP read)
    (step : A → Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ)
    (hstep : ∀ a,IsKrausCPTP (step a))
    (recvec : ((i : I) → (C i →ₗ[K] K)) → EuclideanSpace ℂ O)
    [∀ i,Fintype (leastRows C M i →ₗ[K] K)]
    (ho : ∀ a b,a≠b → inner ℂ (recvec a) (recvec b)=0)
    (hr : ∀ x,read (D.joint x)=outer (recvec (record C x)))
    (hs : ∀ a x,step a (D.joint x)=D.joint (networkStep M off a x)) :
    ∀ i,Fintype.card K ^ Module.finrank K (leastRows C M i) ≤ Fintype.card (U i) := by
  let read' := reify read hread
  let step' := fun a => reify (step a) (hstep a)
  have hb := strong_variable_kraus_64 C M off
    (fun i => tensorCoordinates (D.e i)) (localPrep D) (restPrep D) (jointPrep D)
    read'.family (fun a => (step' a).family) recvec (matrix_product_encoding D) ho
    (fun x => physical_output_ensemble read' _ _ (by
      rw [show ensembleMatrix (jointPrep D x) = D.joint x from psd_column_reconstruction _ _]
      simpa [ensembleMatrix] using hr x))
    (fun a x => physical_output_ensemble (step' a) _ _ (by
      change step a (ensembleMatrix (psdColumn (D.joint x) (D.jointPSD x))) =
        ensembleMatrix (psdColumn (D.joint (networkStep M off a x)) (D.jointPSD _))
      simpa only [psd_column_reconstruction] using hs a x))
  intro i
  simpa [finrank_euclideanSpace] using hb i

theorem physical_weak_65 {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (off : A → Plant X)
    (read : List A → Matrix J J ℂ →ₗ[ℂ] Matrix O O ℂ)
    (hread : ∀ w,IsKrausCPTP (read w))
    (recvec : ((i : I) → (C i →ₗ[K] K)) → EuclideanSpace ℂ O)
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    (ho : ∀ a b,a≠b → inner ℂ (recvec a) (recvec b)=0)
    (hr : ∀ w x,read w (D.joint x)=outer (recvec (record C (run (networkStep M off) w x)))) :
    ∀ i,Fintype.card K ^ Module.finrank K (localRows C M i) ≤ Fintype.card (U i) := by
  let read' := fun w => reify (read w) (hread w)
  have hb := weak_variable_kraus_65 C M off
    (fun i => tensorCoordinates (D.e i)) (localPrep D) (restPrep D) (jointPrep D)
    (fun w => (read' w).family) recvec (matrix_product_encoding D) ho
    (fun w x => physical_output_ensemble (read' w) _ _ (by
      rw [show ensembleMatrix (jointPrep D x) = D.joint x from psd_column_reconstruction _ _]
      simpa [ensembleMatrix] using hr w x))
  intro i
  simpa [finrank_euclideanSpace] using hb i

end
end Nightfall.GSP.Manuscript.MatrixBridge
