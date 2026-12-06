import GSPManuscriptClassicalStatements

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Fano

noncomputable section

section JointCode
variable {Q M : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]
  [Fintype M] [DecidableEq M] {d : ℕ}

theorem actual_code_fano (p : (Fin d→Q)×M→ℝ)
    (hp : ∀ z,0≤p z) (hp1 : ∑ z,p z=1)
    (guess : Fin d→M→Q) :
    (∀ i,0≤codeError p (guess i) i ∧ codeError p (guess i) i≤1) ∧
    (∑ m,sliceMass Prod.snd p m *
      entropy (sliceMass Prod.fst (conditionalMass Prod.snd p m))) ≤
    ∑ i,fanoTerm (Fintype.card Q) (codeError p (guess i) i) := by
  classical
  let w := sliceMass Prod.snd p
  let post := fun m => sliceMass Prod.fst (conditionalMass Prod.snd p m)
  let err := fun i m => if w m=0 then 0 else 1-marginal (post m) i (guess i m)
  have hw0 : ∀ m,0≤w m := slice_nonneg Prod.snd p hp
  have hw1 : ∑ m,w m=1 := (slice_mass_total Prod.snd p).trans hp1
  have hpost0 : ∀ m x,0≤post m x :=
    fun m => slice_nonneg Prod.fst _ (conditional_nonneg Prod.snd p hp m)
  have hpost1 : ∀ m,w m≠0 → ∑ x,post m x=1 :=
    fun m hm => (slice_mass_total Prod.fst _).trans (conditional_total Prod.snd p m hm)
  have hm0 : ∀ m i a,0≤ marginal (post m) i a :=
    fun m i => slice_nonneg _ _ (hpost0 m)
  have hm1 : ∀ m,w m≠0 → ∀ i,∑ a,marginal (post m) i a=1 :=
    fun m hm i => (slice_mass_total _ _).trans (hpost1 m hm)
  have he : ∀ i m,err i m∈Set.Icc (0:ℝ) 1 := by
    intro i m
    by_cases hm : w m=0
    · simp [err,hm]
    · simp only [err,hm,if_false,Set.mem_Icc]
      exact ⟨sub_nonneg.mpr (mass_le_one _ (hm0 m i) (hm1 m hm i) _),
        by linarith [hm0 m i (guess i m)]⟩
  have hgood (i : Fin d) (m : M) :
      w m*marginal (post m) i (guess i m)=
        ∑ z : (Fin d→Q)×M, if z.2=m ∧ z.1 i=guess i m then p z else 0 := by
    have hcomp := congrFun (slice_composition Prod.fst (fun x : Fin d→Q=>x i)
      (conditionalMass Prod.snd p m)) (guess i m)
    change w m*sliceMass (fun x : Fin d→Q=>x i)
      (sliceMass Prod.fst (conditionalMass Prod.snd p m)) (guess i m)=_
    rw [hcomp]
    change w m*(∑ z : (Fin d→Q)×M,
      if z.1 i=guess i m then conditionalMass Prod.snd p m z else 0)=_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases h : z.1 i=guess i m
    · simp only [h,if_true,and_true]
      exact slice_times_conditional Prod.snd p hp m z
    · simp [h]
  have hactual (i : Fin d) : ∑ m,w m*err i m=codeError p (guess i) i := by
    have hrow : ∀ m,w m*err i m=w m*(1-marginal (post m) i (guess i m)) := by
      intro m
      by_cases hm : w m=0 <;> simp [err,hm]
    simp_rw [hrow,mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,hw1]
    simp_rw [hgood]
    rw [Finset.sum_comm]
    unfold codeError
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.sum_eq_single z.2]
    · simp
    · intro m hm hne
      simp [Ne.symm hne]
    · simp
  have hδ : ∀ i,0≤codeError p (guess i) i ∧ codeError p (guess i) i≤1 := by
    intro i
    rw [←hactual i]
    constructor
    · exact Finset.sum_nonneg (fun m _=>mul_nonneg (hw0 m) (he i m).1)
    · rw [←hw1]
      exact Finset.sum_le_sum (fun m _=>by
        simpa using mul_le_mul_of_nonneg_left (he i m).2 (hw0 m))
  refine ⟨hδ,?_⟩
  have hsub : ∀ m,w m*entropy (post m)≤
      ∑ i,w m*entropy (marginal (post m) i) := by
    intro m
    by_cases hm : w m=0
    · simp [hm]
    · rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (entropy_subadditivity (post m) (hpost0 m) (hpost1 m hm)) (hw0 m)
  have hfano (i : Fin d) : (∑ m,w m*entropy (marginal (post m) i))≤
      fanoTerm (Fintype.card Q) (codeError p (guess i) i) := by
    have hf (m : M) : w m*entropy (marginal (post m) i)≤
        w m*fanoTerm (Fintype.card Q) (err i m) := by
      by_cases hm : w m=0
      · simp [hm]
      · exact mul_le_mul_of_nonneg_left
          (by simpa [err,hm] using fano_one _ (hm0 m i) (hm1 m hm i) (guess i m))
          (hw0 m)
    have hJ := (fano_concave (Fintype.card Q)).le_map_sum (t := Finset.univ)
      (fun m _=>hw0 m) hw1 (fun m _=>he i m)
    simp only [smul_eq_mul] at hJ
    rw [hactual i] at hJ
    exact (Finset.sum_le_sum (fun m _=>hf m)).trans hJ
  change (∑ m,w m*entropy (post m))≤_
  calc
    _ ≤ ∑ m,∑ i,w m*entropy (marginal (post m) i) :=
      Finset.sum_le_sum (fun m _=>hsub m)
    _ = ∑ i,∑ m,w m*entropy (marginal (post m) i) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun i _=>hfano i)

theorem actual_code_ledger (p : (Fin d→Q)×M→ℝ)
    (hp : ∀ z,0≤p z) (hp1 : ∑ z,p z=1)
    (hu : sliceMass Prod.fst p=uniform (Fin d→Q)) (guess : Fin d→M→Q) :
    (∀ i,0≤codeError p (guess i) i ∧ codeError p (guess i) i≤1) ∧
    (d:ℝ)*Real.log (Fintype.card Q)-∑ i,fanoTerm (Fintype.card Q)
      (codeError p (guess i) i)≤Real.log (Fintype.card M) := by
  obtain ⟨he,hf⟩ := actual_code_fano p hp hp1 guess
  have hcap := message_capacity p hp hp1
  rw [hu,uniform_entropy,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at hcap
  exact ⟨he,by linarith⟩

end JointCode

theorem classical_seeded_ledger_44 : ClassicalSeededLedger44 := by
  classical
  intro Q M R _ _ _ _ _ _ d w p guess hw0 hw1 hp0 hp1 hu
  dsimp only
  let δ := fun i=>∑ r,w r*codeError (p r) (guess r i) i
  have h := fun r=>actual_code_ledger (p r) (hp0 r) (hp1 r) (hu r) (guess r)
  have hδ : ∀ i,0≤δ i ∧ δ i≤1 := by
    intro i
    constructor
    · exact Finset.sum_nonneg (fun r _=>mul_nonneg (hw0 r) ((h r).1 i).1)
    · change (∑ r,w r*codeError (p r) (guess r i) i)≤1
      rw [←hw1]
      exact Finset.sum_le_sum (fun r _=>by
        simpa using mul_le_mul_of_nonneg_left ((h r).1 i).2 (hw0 r))
  have hJ (i : Fin d) :
      (∑ r,w r*fanoTerm (Fintype.card Q) (codeError (p r) (guess r i) i))≤
      fanoTerm (Fintype.card Q) (δ i) := by
    have hj := (fano_concave (Fintype.card Q)).le_map_sum (t := Finset.univ)
      (fun r _=>hw0 r) hw1 (fun r _=>(h r).1 i)
    simpa only [smul_eq_mul,δ] using hj
  have hc := Finset.sum_le_sum (fun r (_ : r∈Finset.univ) =>
    mul_le_mul_of_nonneg_left (h r).2 (hw0 r))
  simp_rw [mul_sub,Finset.mul_sum] at hc
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,hw1,one_mul,
    ←Finset.sum_mul,hw1,one_mul] at hc
  rw [Finset.sum_comm (f := fun r i=>w r*fanoTerm (Fintype.card Q)
    (codeError (p r) (guess r i) i))] at hc
  have hj := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>hJ i)
  exact ⟨hδ,by linarith⟩

end
end Nightfall.GSP.Manuscript
