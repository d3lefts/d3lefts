import GSPBasisExperiments
import GSPAccessOperational
import GSPQuantumOperational

namespace Nightfall.GSP.Predictive
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Nightfall.GSP.Linear Nightfall.GSP.AffineInformation Nightfall.GSP.Fano
open Nightfall.GEv6 Nightfall.GSP.QuantumRAC

noncomputable section
variable {K I : Type} [Field K] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I]
variable {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
  [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
  [∀ i,Fintype (X i)]
variable {A : Type} (C : DualTuple K X)
variable (M : A→(i j : I)→X j→ₗ[K] X i) (off : A→Plant X)

/-- One fixed executable basis of global output experiments. The tests
are selected only after the input has been encoded. -/
structure Designated where
  basis : Module.Basis (Fin (Module.finrank K (predictRows C M))) K (predictRows C M)
  node : Fin (Module.finrank K (predictRows C M))→I
  obs : (j : Fin (Module.finrank K (predictRows C M)))→ X (node j)→ₗ[K] K
  word : Fin (Module.finrank K (predictRows C M))→List A
  valid : ∀ j,obs j∈C (node j)
  eq_row : ∀ j,(basis j).val=((obs j).comp (readBlock (node j))).comp (wordLinear M (word j))

theorem designated_exists : Nonempty (Designated C M) := by
  classical
  obtain ⟨b,hb,_⟩ := central_basis_experiments C M
  choose l g hg w he using hb
  exact ⟨⟨b,l,g,w,hg,he⟩⟩

def Designated.output (D : Designated C M)
    (j : Fin (Module.finrank K (predictRows C M))) (x : Plant X) : K :=
  D.obs j (run (networkStep M off) (D.word j) x (D.node j))

theorem designated_local_output (D : Designated C M) (i : I)
    (j : Fin (Module.finrank K (predictRows C M))) (x : X i) (z : Plant X) :
    D.output C M off j (Function.update z i x) =
      restrictMap i (D.basis j).val x + D.output C M off j (Function.update z i 0) := by
  classical
  have h := local_experiment_offset M off i (D.node j) (D.obs j) (D.word j)
    (Function.update z i x)
  rw [←D.eq_row] at h
  simpa [Designated.output,Function.update_idem] using h

theorem designated_central_output (D : Designated C M)
    (j : Fin (Module.finrank K (predictRows C M))) (x : Plant X) :
    D.output C M off j x = (D.basis j).val x+D.output C M off j 0 := by
  rw [D.eq_row]
  have h := congrArg (fun z : Plant X=>D.obs j (z (D.node j)))
    (word_difference M off (D.word j) x 0)
  change D.obs j (run (networkStep M off) (D.word j) x (D.node j) -
    run (networkStep M off) (D.word j) 0 (D.node j)) = _ at h
  rw [map_sub,sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

/-- Literal local classical converse for every selected experiment in
one common global basis, with the actual stochastic encoder and raw
output guess. S includes the independent seed, other original blocks,
other encoder outputs, and the independent decoder random tape. -/
theorem controlled_classical_local (D : Designated C M) (i : I)
    {S L : Type} [Fintype S] [Fintype L] [DecidableEq L]
    (weight : S→ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (context : S→Plant X)
    (enc : S→X i→L→ℝ)
    (he : ∀ s x l,0≤enc s x l) (he1 : ∀ s x,∑ l,enc s x l=1)
    (guess : S→Fin (Module.finrank K (predictRows C M))→L→K)
    (ε : ℝ) (hq : 2≤Fintype.card K) (hε : ε≤1-(Fintype.card K:ℝ)⁻¹)
    (herr : ∀ j, (∑ s,weight s*(1-∑ x : X i,∑ l : L,
      if D.output C M off j (Function.update (context s) i x)=guess s j l
        then uniform (X i) x*enc s x l else 0))≤ε) :
    (Module.finrank K (localRows C M i):ℝ)*
      (Real.log (Fintype.card K)-fanoTerm (Fintype.card K) ε)≤Real.log (Fintype.card L) := by
  classical
  obtain ⟨E,pick,hE,hU⟩ := local_basis_from_global C M i D.basis
  let g := fun s j l => guess s (pick j) l - D.output C M off (pick j)
    (Function.update (context s) i 0)
  apply actual_kernel_access weight hw hw1 E hU enc he he1 g ε hq hε
  intro j
  refine le_trans (le_of_eq ?_) (herr (pick j))
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro l _
  apply if_congr
  · change E x j=guess s (pick j) l-D.output C M off (pick j)
      (Function.update (context s) i 0) ↔ _
    have ho := designated_local_output C M off D i (pick j) x (context s)
    rw [←hE] at ho
    rw [eq_sub_iff_add_eq,ho]
  · rfl
  · rfl

/-- Centralized classical encoder with the same basis and raw outputs. -/
theorem controlled_classical_central (D : Designated C M)
    {S L : Type} [Fintype S] [Fintype L] [DecidableEq L]
    (weight : S→ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (enc : S→Plant X→L→ℝ)
    (he : ∀ s x l,0≤enc s x l) (he1 : ∀ s x,∑ l,enc s x l=1)
    (guess : S→Fin (Module.finrank K (predictRows C M))→L→K)
    (ε : ℝ) (hq : 2≤Fintype.card K) (hε : ε≤1-(Fintype.card K:ℝ)⁻¹)
    (herr : ∀ j, (∑ s,weight s*(1-∑ x : Plant X,∑ l : L,
      if D.output C M off j x=guess s j l then uniform (Plant X) x*enc s x l else 0))≤ε) :
    (Module.finrank K (predictRows C M):ℝ)*
      (Real.log (Fintype.card K)-fanoTerm (Fintype.card K) ε)≤Real.log (Fintype.card L) := by
  classical
  obtain ⟨E,hE,_,hU⟩ := basis_uniform_eval (predictRows C M) D.basis
  let g := fun s j l => guess s j l-D.output C M off j 0
  apply actual_kernel_access weight hw hw1 E hU enc he he1 g ε hq hε
  intro j
  refine le_trans (le_of_eq ?_) (herr j)
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro l _
  apply if_congr
  · change E x j=guess s j l-D.output C M off j 0 ↔ _
    have ho := designated_central_output C M off D j x
    rw [←hE] at ho
    rw [eq_sub_iff_add_eq,ho]
  · rfl
  · rfl

/-- Product quantum initialization with a genuine history-producing
CPTP channel and a designated experiment output measurement. No
assumed entropy inequality or substituted error event. -/
theorem controlled_quantum_local (D : Designated C M) (i : I)
    {S B H : Type} [Fintype S] [Fintype B] [DecidableEq B]
    [Fintype H] [DecidableEq H] {d : ℕ} (hd : 0<d)
    (ρ : X i→Density d)
    (weight : S→ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (context : S→Plant X)
    (σ : S→Matrix B B ℂ) (hσ : ∀ s,(σ s).PosSemidef) (hσ1 : ∀ s,(σ s).trace=1)
    (T : Fin (Module.finrank K (predictRows C M)) →
      Matrix (Fin d × B) (Fin d × B) ℂ →ₗ[ℂ] Matrix H H ℂ)
    (hT : ∀ j,IsKrausCPTP (T j))
    (E : Fin (Module.finrank K (predictRows C M))→MatrixMeasurement K H)
    (ε : ℝ) (hq : 2≤Fintype.card K) (hε : ε≤1-(Fintype.card K:ℝ)⁻¹)
    (herr : ∀ j,1-∑ x : X i,uniform (X i) x*(∑ s,weight s*
      ((T j (Matrix.preparationMap (σ s) (ρ x).mat)) *
        (E j).effect (D.output C M off j (Function.update (context s) i x))).trace.re)≤ε) :
    (Module.finrank K (localRows C M i):ℝ)*
      (Real.log (Fintype.card K)-fanoTerm (Fintype.card K) ε)≤Real.log d := by
  classical
  obtain ⟨read,pick,hread,hU⟩ := local_basis_from_global C M i D.basis
  apply quantum_product_plant_access hq hd read hU ρ weight hw hw1 σ hσ hσ1
    (fun j=>T (pick j)) (fun j=>hT (pick j)) (fun j=>E (pick j))
    (fun s j=>D.output C M off (pick j) (Function.update (context s) i 0)) ε hε
  intro j
  refine le_trans (le_of_eq ?_) (herr (pick j))
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  have ho := designated_local_output C M off D i (pick j) x (context s)
  rw [←hread] at ho
  rw [ho]

/-- Centralized quantum encoder and arbitrary post-initialization
history-producing channel and output measurement. -/
theorem controlled_quantum_central (D : Designated C M)
    {H : Type} [Fintype H] [DecidableEq H] {d : ℕ} (hd : 0<d)
    (ρ : Plant X→Density d)
    (T : Fin (Module.finrank K (predictRows C M)) →
      Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix H H ℂ)
    (hT : ∀ j,IsKrausCPTP (T j))
    (E : Fin (Module.finrank K (predictRows C M))→MatrixMeasurement K H)
    (ε : ℝ) (hq : 2≤Fintype.card K) (hε : ε≤1-(Fintype.card K:ℝ)⁻¹)
    (herr : ∀ j,1-∑ x : Plant X,uniform (Plant X) x*
      ((T j (ρ x).mat)*(E j).effect (D.output C M off j x)).trace.re≤ε) :
    (Module.finrank K (predictRows C M):ℝ)*
      (Real.log (Fintype.card K)-fanoTerm (Fintype.card K) ε)≤Real.log d := by
  classical
  obtain ⟨read,hread,_,hU⟩ := basis_uniform_eval (predictRows C M) D.basis
  let P := fun j=>relabelMeasurement (Equiv.addRight (D.output C M off j 0))
    (pullMeasurement (T j) (hT j) (E j))
  apply quantum_uniform_image_access hq hd read hU ρ P ε hε
  intro j
  have he (x : Plant X) : born (ρ x) (P j) (read x j) =
      ((T j (ρ x).mat)*(E j).effect (D.output C M off j x)).trace.re := by
    rw [designated_central_output C M off D,←hread]
    change born (ρ x) (pullMeasurement (T j) (hT j) (E j))
      (read x j + D.output C M off j 0) = _
    exact born_pullMeasurement _ _ _ _ _
  simp_rw [he]
  exact herr j

end
end Nightfall.GSP.Predictive
