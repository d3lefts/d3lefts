import GSPMatrixConverses

namespace Nightfall.GSP.Manuscript.MatrixBridge
open scoped BigOperators InnerProductSpace Matrix ComplexOrder MatrixOrder
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Quantum
noncomputable section

variable {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X U R : I → Type} {J : Type}
  [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,FiniteDimensional K (X i)]
  [∀ i,Fintype (U i)] [∀ i,DecidableEq (U i)]
  [∀ i,Fintype (R i)] [∀ i,DecidableEq (R i)]
  [Fintype J] [DecidableEq J]

abbrev WordRecords {A : Type} (C : DualTuple K X) (w : List A) :=
  Fin (w.length+1) → (i : I) → (C i →ₗ[K] K)

def actualWordRecord {A : Type} (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X)
    (w : List A) (x : Plant X) : WordRecords C w :=
  fun t => record C (run (networkStep M off) (w.take t) x)

/-- Literal whole-history physical converse. Each control word may
have its own complete history output and Kraus cardinality. -/
theorem physical_weak_whole_history {A : Type}
    (D : MatrixProductPlant (X := X) (U := U) (R := R) (J := J))
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (off : A → Plant X)
    [∀ i,Fintype (C i →ₗ[K] K)] [∀ i,DecidableEq (C i →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    (read : (w : List A) → Matrix J J ℂ →ₗ[ℂ] Matrix (WordRecords C w) (WordRecords C w) ℂ)
    (hc : ∀ w,IsKrausCPTP (read w))
    (hr : ∀ w x,read w (D.joint x)=outer (classicalBasis (actualWordRecord C M off w x))) :
    ∀ i,Fintype.card K ^ Module.finrank K (localRows C M i) ≤ Fintype.card (U i) := by
  classical
  let prep := jointPrep D
  let loc := localPrep D
  let rst := restPrep D
  have hp := matrix_product_encoding D
  have hb := weak_quantum_dimension_core C M off (fun i x => ensembleSupport (loc i x))
    (by
      intro i x
      obtain ⟨p,hp0⟩ := normalized_ensemble_nonzero (loc i x) (hp.1 i x)
      exact ⟨loc i x p,Submodule.subset_span ⟨p,rfl⟩,hp0⟩)
    (by
      intro i u v b w hne
      let x := Function.update b i u
      let y := Function.update b i v
      have hf : ∀ j,j ≠ i → x j = y j := by
        intro j hj
        simp [x,y,Function.update_of_ne hj]
      have hdiff : actualWordRecord C M off w x ≠ actualWordRecord C M off w y := by
        intro h
        apply hne
        have hh := congrFun h ⟨w.length, Nat.lt_succ_self _⟩
        simpa [actualWordRecord,x,y] using hh
      let L := reify (read w) (hc w)
      have he (z : Plant X) :
          SameDensity (outputEnsemble L.family (prep z))
            (fun _ : Unit => classicalBasis (actualWordRecord C M off w z)) := by
        apply physical_output_ensemble L
        rw [show ensembleMatrix (prep z) = D.joint z from psd_column_reconstruction _ _]
        simpa [ensembleMatrix] using hr w z
      have ho (a b : WordRecords C w) (h : a ≠ b) :
          inner ℂ (classicalBasis a) (classicalBasis b)=0 := by
        simp [classicalBasis,EuclideanSpace.inner_single_left,PiLp.single_apply,h,Ne.symm h]
      have h := common_record_separates (fun j => tensorCoordinates (D.e j))
        loc rst prep hp L.family (actualWordRecord C M off w) classicalBasis ho he i x y hf hdiff
      simpa [x,y] using h)
  intro i
  simpa [finrank_euclideanSpace] using hb i

end
end Nightfall.GSP.Manuscript.MatrixBridge
