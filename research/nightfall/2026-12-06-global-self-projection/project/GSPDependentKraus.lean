import GSPManuscriptQuantumEndpoints

namespace Nightfall.GSP.Manuscript
open scoped InnerProductSpace BigOperators
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Quantum
noncomputable section

section CommonChannel
variable {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X H R P W : I → Type} {J O E Q : Type}
  [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
  [∀ i,FiniteDimensional K (X i)]
  [∀ i,NormedAddCommGroup (H i)] [∀ i,InnerProductSpace ℂ (H i)]
  [∀ i,FiniteDimensional ℂ (H i)]
  [∀ i,NormedAddCommGroup (R i)] [∀ i,InnerProductSpace ℂ (R i)]
  [∀ i,Fintype (P i)] [∀ i,Fintype (W i)]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
  [NormedAddCommGroup O] [InnerProductSpace ℂ O] [FiniteDimensional ℂ O]
  [Fintype E] [Fintype Q]

/-- Different physical modes may have different finite Kraus ranks.
No global bound or common padded index is required for the converse. -/
theorem strong_variable_kraus_64 {A : Type} {ES : A → Type} [∀ a,Fintype (ES a)]
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (off : A → Plant X)
    (T : ∀ i,ProductPreparation (H i) (R i) J)
    (v : ∀ i,X i → P i → H i)
    (rest : ∀ i,Plant X → W i → R i)
    (prep : Plant X → Q → J)
    (read : KrausFamily J O E) (step : (a : A) → KrausFamily J J (ES a))
    (recvec : ((i : I) → (C i →ₗ[K] K)) → O)
    [∀ i,Fintype (leastRows C M i →ₗ[K] K)]
    (hp : ProductEncoding T v rest prep)
    (ho : ∀ a b,a≠b → inner ℂ (recvec a) (recvec b)=0)
    (hread : ∀ x,SameDensity (outputEnsemble read (prep x))
      (fun _ : Unit => recvec (record C x)))
    (hstep : ∀ a x,SameDensity (outputEnsemble (step a) (prep x))
      (prep (networkStep M off a x))) :
    ∀ i,Fintype.card K ^ Module.finrank K (leastRows C M i) ≤ Module.finrank ℂ (H i) := by
  classical
  apply strong_quantum_dimension_core C M off (fun i x => ensembleSupport (v i x))
  · intro i x
    obtain ⟨p,hp0⟩ := normalized_ensemble_nonzero (v i x) (hp.1 i x)
    exact ⟨v i x p,Submodule.subset_span ⟨p,rfl⟩,hp0⟩
  · intro i f hf u w hne
    let x := Function.update (0 : Plant X) i u
    let y := Function.update (0 : Plant X) i w
    have hfix : ∀ j,j≠i → x j=y j := by
      intro j hj; simp [x,y,Function.update_of_ne hj]
    have hneq : record C x≠record C y := by
      intro h
      have hh := DFunLike.congr_fun (congrFun h i) ⟨f,hf⟩
      change f (x i)=f (y i) at hh
      exact hne (by simpa [x,y] using hh)
    have hh := common_record_separates T v rest prep hp read (record C) recvec ho hread i x y hfix hneq
    simpa [x,y] using hh
  · intro a i j u w horth
    let x := Function.update (0 : Plant X) j u
    let y := Function.update (0 : Plant X) j w
    let nx := networkStep M off a x
    let ny := networkStep M off a y
    have hfix : ∀ k,k≠j → x k=y k := by
      intro k hk; simp [x,y,Function.update_of_ne hk]
    have he := hp.2.2.1 j x y hfix
    have hu := density_trans (density_symm (channel_density_congr (step a) _ _ (hp.2.2.2 j x)))
      (density_trans (hstep a x) (hp.2.2.2 i nx))
    have hv := density_trans (density_symm (channel_density_congr (step a) _ _ (hp.2.2.2 j y)))
      (density_trans (hstep a y) (hp.2.2.2 i ny))
    rw [←he] at hv
    have hnx : nx i=M a i j u+off a i := networkStep_single M off a i j u
    have hny : ny i=M a i j w+off a i := networkStep_single M off a i j w
    have horth' : OrthogonalSupports (ensembleSupport (v i (nx i))) (ensembleSupport (v i (ny i))) := by
      rw [hnx,hny]; exact horth
    have hh := exact_product_evolution_backward (step a) (T j) (T i)
      _ _ (rest j x) _ _ _ _
      (normalized_ensemble_nonzero _ (hp.2.1 j x)) hu hv horth'
    simpa [x,y] using hh

/-- Each fixed word may use a different finite environment.
The output record is still produced by a common channel for that word. -/
theorem weak_variable_kraus_65 {A : Type} {EW : List A → Type} [∀ w,Fintype (EW w)]
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (off : A → Plant X)
    (T : ∀ i,ProductPreparation (H i) (R i) J)
    (v : ∀ i,X i → P i → H i)
    (rest : ∀ i,Plant X → W i → R i)
    (prep : Plant X → Q → J)
    (read : (w : List A) → KrausFamily J O (EW w))
    (recvec : ((i : I) → (C i →ₗ[K] K)) → O)
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    (hp : ProductEncoding T v rest prep)
    (ho : ∀ a b,a≠b → inner ℂ (recvec a) (recvec b)=0)
    (hr : ∀ w x,SameDensity (outputEnsemble (read w) (prep x))
      (fun _ : Unit => recvec (record C (run (networkStep M off) w x)))) :
    ∀ i,Fintype.card K ^ Module.finrank K (localRows C M i) ≤ Module.finrank ℂ (H i) := by
  classical
  apply weak_quantum_dimension_core C M off (fun i x => ensembleSupport (v i x))
  · intro i x
    obtain ⟨p,hp0⟩ := normalized_ensemble_nonzero (v i x) (hp.1 i x)
    exact ⟨v i x p,Submodule.subset_span ⟨p,rfl⟩,hp0⟩
  · intro i u v0 b w hne
    let x := Function.update b i u
    let y := Function.update b i v0
    have hfix : ∀ j,j≠i → x j=y j := by
      intro j hj; simp [x,y,Function.update_of_ne hj]
    have hh := common_record_separates T v rest prep hp (read w)
      (fun z => record C (run (networkStep M off) w z)) recvec ho (hr w) i x y hfix hne
    simpa [x,y] using hh

end CommonChannel
end
end Nightfall.GSP.Manuscript
