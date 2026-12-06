import GSPManuscriptQuantumStatements

namespace Nightfall.GSP.Manuscript
open scoped InnerProductSpace BigOperators
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Quantum
noncomputable section

section Density
variable {H G : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem density_trans {P Q R : Type} [Fintype P] [Fintype Q] [Fintype R]
    {u : P → H} {v : Q → H} {w : R → H}
    (h : SameDensity u v) (g : SameDensity v w) : SameDensity u w :=
  fun z => (h z).trans (g z)

theorem density_symm {P Q : Type} [Fintype P] [Fintype Q]
    {u : P → H} {v : Q → H} (h : SameDensity u v) : SameDensity v u :=
  fun z => (h z).symm

/-- Density equality survives the same physical channel. This is the
missing representation-independence bridge between the individual
tensor factorizations and a single global CPTP evolution. -/
theorem channel_density_congr {E P Q : Type} [Fintype E] [Fintype P] [Fintype Q]
    (C : KrausFamily H G E) (u : P → H) (v : Q → H) (h : SameDensity u v) :
    SameDensity (outputEnsemble C u) (outputEnsemble C v) := by
  intro z
  unfold densityQuadratic
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e he
  simp only [outputEnsemble,←LinearMap.adjoint_inner_right]
  exact h (LinearMap.adjoint (C.op e) z)

end Density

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

/-- A changed local sender with fixed rest is separated by a single
common exact record-producing channel whenever its classical outputs
differ. The proof does not assume separate binary witnesses. -/
theorem common_record_separates
    (T : ∀ i,ProductPreparation (H i) (R i) J)
    (v : ∀ i,X i → P i → H i)
    (rest : ∀ i,Plant X → W i → R i) (prep : Plant X → Q → J)
    (hp : ProductEncoding T v rest prep)
    (read : KrausFamily J O E) {L : Type} (label : Plant X → L)
    (recvec : L → O)
    (ho : ∀ a b,a≠b → inner ℂ (recvec a) (recvec b)=0)
    (hr : ∀ x,SameDensity (outputEnsemble read (prep x))
      (fun _ : Unit => recvec (label x)))
    (i : I) (x y : Plant X)
    (hfix : ∀ j,j≠i → x j=y j) (hne : label x≠label y) :
    OrthogonalSupports (ensembleSupport (v i (x i))) (ensembleSupport (v i (y i))) := by
  have he := hp.2.2.1 i x y hfix
  have hu := density_trans (density_symm (channel_density_congr read _ _ (hp.2.2.2 i x))) (hr x)
  have hv := density_trans (density_symm (channel_density_congr read _ _ (hp.2.2.2 i y))) (hr y)
  rw [←he] at hv
  apply exact_record_backward read (T i) _ _ (rest i x) _ _
    (normalized_ensemble_nonzero _ (hp.2.1 i x)) hu hv
  apply ensemble_orthogonal_of_generators
  intro a b
  exact ho _ _ hne

theorem strong_common_channel_64 {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (off : A → Plant X)
    (T : ∀ i,ProductPreparation (H i) (R i) J)
    (v : ∀ i,X i → P i → H i)
    (rest : ∀ i,Plant X → W i → R i)
    (prep : Plant X → Q → J)
    (read : KrausFamily J O E) (step : A → KrausFamily J J E)
    (recvec : ((i : I) → (C i →ₗ[K] K)) → O)
    [∀ i,Fintype (leastRows C M i →ₗ[K] K)] :
    StrongCommonChannel64 C M off T v rest prep read step recvec := by
  classical
  intro hp ho hread hstep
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

theorem weak_common_channel_65 {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (off : A → Plant X)
    (T : ∀ i,ProductPreparation (H i) (R i) J)
    (v : ∀ i,X i → P i → H i)
    (rest : ∀ i,Plant X → W i → R i)
    (prep : Plant X → Q → J)
    (read : List A → KrausFamily J O E)
    (recvec : ((i : I) → (C i →ₗ[K] K)) → O)
    [∀ i,Fintype (localRows C M i →ₗ[K] K)] :
    WeakCommonChannel65 C M off T v rest prep read recvec := by
  classical
  intro hp ho hr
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

/-- Every classical finite map is a physical quantum channel on the
orthogonal basis memory, given by one Kraus operator per input label. -/
def classicalBasis {L : Type} [Fintype L] [DecidableEq L] (a : L) :
    EuclideanSpace ℂ L := EuclideanSpace.single a 1

def classicalMapKraus {L T : Type} [Fintype L] [DecidableEq L]
    [Fintype T] [DecidableEq T] (f : L → T) :
    KrausFamily (EuclideanSpace ℂ L) (EuclideanSpace ℂ T) L where
  op := fun a =>
    { toFun := fun x => x a • classicalBasis (f a)
      map_add' := by intro x y; simp [add_smul]
      map_smul' := by intro c x; simp [smul_smul] }
  complete := by
    intro x y
    simp only [LinearMap.coe_mk,AddHom.coe_mk,inner_smul_left,inner_smul_right,
      classicalBasis,EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm,mul_left_comm]

theorem classical_basis_map {L T : Type} [Fintype L] [DecidableEq L]
    [Fintype T] [DecidableEq T] (f : L → T) (a : L) :
    SameDensity (outputEnsemble (classicalMapKraus f) (fun _ : Unit => classicalBasis a))
      (fun _ : Unit => classicalBasis (f a)) := by
  classical
  intro z
  unfold densityQuadratic
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique,outputEnsemble,classicalMapKraus,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_eq_single a]
  · simp [classicalBasis]
  · intro b hb hne
    simp [classicalBasis,hne,Ne.symm hne]
  · simp

end
end Nightfall.GSP.Manuscript
