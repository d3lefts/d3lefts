import WeightedSpectralCoefficientRisk

/-! Weighted terminal: actual original-bit query tree and simultaneous
risk guarantee for all invariant laws. Reuses the new parent paper's
conditional derivative identity, source-oblivious tree compilation,
selector and power-potential recurrence. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def weightedCloseSet (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hc3 : ((3*d-1:ℕ):ℝ) ≤ 2*c) (A : Finset ι) : Finset ι :=
  Classical.choose (weighted_clean_closure D d m hd hm c hc1 hc2 hc3 A)

theorem weightedCloseSet_spec (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hc3 : ((3*d-1:ℕ):ℝ) ≤ 2*c) (A : Finset ι) :
    let B := weightedCloseSet D d m hd hm c hc1 hc2 hc3 A
    A ⊆ B ∧ WeightedClean D B d m ∧
      (B.card:ℝ)-A.card ≤ c*((dualRank D B:ℝ)-dualRank D A) :=
  Classical.choose_spec (weighted_clean_closure D d m hd hm c hc1 hc2 hc3 A)

noncomputable def weightedNextRead (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hc3 : ((3*d-1:ℕ):ℝ) ≤ 2*c)
    (chooseCoord : History ι → Option ι) (h : History ι) : Finset ι :=
  match chooseCoord h with
  | none => h.1
  | some i => weightedCloseSet D d m hd hm c hc1 hc2 hc3 (insert i h.1)

theorem weightedNextRead_spec (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hc3 : ((3*d-1:ℕ):ℝ) ≤ 2*c)
    (chooseCoord : History ι → Option ι) (h : History ι)
    (hclean : WeightedClean D h.1 d m) :
    let B := weightedNextRead D d m hd hm c hc1 hc2 hc3 chooseCoord h
    h.1 ⊆ B ∧ WeightedClean D B d m ∧
      (B.card:ℝ)-h.1.card ≤ 1+c*((dualRank D B:ℝ)-dualRank D h.1) := by
  classical
  have hc : 0 ≤ c := le_trans (by positivity : (0:ℝ) ≤ ((2*d-2:ℕ):ℝ)) hc1
  cases he : chooseCoord h with
  | none => simp [weightedNextRead,he,hclean]
  | some i =>
    let A' := insert i h.1
    have hsub : h.1 ⊆ A' := Finset.subset_insert _ _
    have hr := dualRank_mono D hsub
    have hr' : (dualRank D h.1:ℝ) ≤ dualRank D A' := by exact_mod_cast hr
    have hcard : (A'.card:ℝ) ≤ (h.1.card:ℝ)+1 := by
      exact_mod_cast Finset.card_insert_le i h.1
    obtain ⟨hs,hcB,hcost⟩ := weightedCloseSet_spec D d m hd hm c hc1 hc2 hc3 A'
    simp only [weightedNextRead,he]
    refine ⟨hsub.trans hs,hcB,?_⟩
    linarith [mul_le_mul_of_nonneg_left hr' hc]

theorem weighted_schedule_rank_budget (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c rho : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hc3 : ((3*d-1:ℕ):ℝ) ≤ 2*c)
    (hslack : c*rho < 1)
    (hdensity : ∀ A : Finset ι, (dualRank D A:ℝ) ≤ rho*A.card)
    (chooseCoord : History ι → Option ι) (x : Word ι) (t : ℕ) :
    let next := weightedNextRead D d m hd hm c hc1 hc2 hc3 chooseCoord
    let A := (runSchedule next x t).1
    WeightedClean D A d m ∧ (A.card:ℝ) ≤ (t:ℝ)/(1-c*rho) := by
  classical
  let next := weightedNextRead D d m hd hm c hc1 hc2 hc3 chooseCoord
  have hc : 0 ≤ c := le_trans (by positivity : (0:ℝ) ≤ ((2*d-2:ℕ):ℝ)) hc1
  have h : ∀ t, WeightedClean D (runSchedule next x t).1 d m ∧
      ((runSchedule next x t).1.card:ℝ) ≤ (t:ℝ)+c*dualRank D (runSchedule next x t).1 := by
    intro t
    induction t with
    | zero =>
      simp only [runSchedule]
      refine ⟨weighted_clean_empty D d m hd hm c rho hc1 hc2 hc3 hslack hdensity,?_⟩
      simp [dualRank_empty]
    | succ t ih =>
      have hs := weightedNextRead_spec D d m hd hm c hc1 hc2 hc3 chooseCoord
        (runSchedule next x t) ih.1
      dsimp [next] at hs
      simp only [runSchedule]
      refine ⟨hs.2.1,?_⟩
      push_cast
      linarith [ih.2,hs.2.2]
  refine ⟨(h t).1,?_⟩
  exact density_charge _ _ _ c rho hc (by linarith) (h t).2 (hdensity _)

theorem weightedNextRead_mono (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hc3 : ((3*d-1:ℕ):ℝ) ≤ 2*c)
    (chooseCoord : History ι → Option ι) (h : History ι) :
    h.1 ⊆ weightedNextRead D d m hd hm c hc1 hc2 hc3 chooseCoord h := by
  cases he : chooseCoord h with
  | none => simp [weightedNextRead,he]
  | some i =>
    simp only [weightedNextRead,he]
    exact (Finset.subset_insert _ _).trans
      (weightedCloseSet_spec D d m hd hm c hc1 hc2 hc3 (insert i h.1)).1


theorem weighted_adaptive_spectral_restoration
    (C : Submodule K (Word ι)) (a : Coeff ι) (d m t : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hmcap : m ≤ if d=2 then 4 else 3) (hdeg : degreeLE a d)
    (hbounded : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c rho : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha)
    (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2 : ℕ) ≤ c) (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hc3 : ((3*d-1:ℕ):ℝ) ≤ 2*c)
    (hslack : c*rho < 1)
    (hdensity : ∀ A : Finset ι, (dualRank (annihilator C) A:ℝ) ≤ rho*A.card) :
    ∃ T : QueryTree ι,
      (∀ x,(T.queries x:ℝ) ≤ (t:ℝ)/(1-c*rho) ∧
        T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ, (∀ x,0 ≤ p x) → (∑ x,p x)=1 →
        invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ 
        riskCap d*(((d:ℝ)/4)^(-(alpha-1))+
          (alpha-1)*(a0/(d:ℝ)^alpha)*(t:ℝ))^(-1/(alpha-1)) := by
  classical
  let D := annihilator C
  let k := a0/(d:ℝ)^alpha
  let e := alpha-1
  let B := ((d:ℝ)/4)^(-e)
  let choose := choosePrimary a k alpha
  let next := weightedNextRead D d m hd hm c hc1 hc2 hc3 choose
  let output := historyOutput a
  let T := compileSchedule next output t (∅,0)
  have hd0 : 0 < d := by omega
  have hdreal : (0:ℝ) < d := by exact_mod_cast hd0
  have hk : 0 ≤ k := by
    dsimp [k]
    exact div_nonneg ha0.le (Real.rpow_nonneg hdreal.le _)
  have he : 0 < e := by dsimp [e]; linarith
  have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  have hnext : ∀ h,h.1 ⊆ next h := weightedNextRead_mono D d m hd hm c hc1 hc2 hc3 choose
  have hbudget (x : Word ι) (j : ℕ) :=
    weighted_schedule_rank_budget D d m hd hm c rho hc1 hc2 hc3 hslack hdensity choose x j
  have hclean (x : Word ι) (j : ℕ) : WeightedClean D (runSchedule next x j).1 d m :=
    (hbudget x j).1
  have hselect (h : History ι) :
      match choose h with
      | none => historyPhi a h=0
      | some i => i ∉ h.1 ∧ k*(historyPhi a h)^alpha ≤ influence (historyCoeff a h) i :=
    choosePrimary_spec a d hd0 hdeg hbounded a0 alpha ha0 halpha hlaw h
  refine ⟨T,?_,?_⟩
  · intro x
    have ht := compiled_schedule_terminal next hnext output x t
    change (T.queries x:ℝ) ≤ _ ∧ T.queries x ≤ _ ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1
    rw [ht.2,ht.1]
    exact ⟨(hbudget x t).2,Finset.card_le_univ _,
      uniform_mean_range _ (history_range a hbounded _)⟩
  · intro p hp0 hp1 hpC
    have hp : invariantMass (annihilator D) p := by
      dsimp [D]
      rw [annihilator_involutive]
      exact hpC
    let u : ℕ → ℝ := fun j => ∑ x,p x*rawPhi a (runSchedule next x j) x
    have huEq (j : ℕ) : u j = ∑ x,p x*historyPhi a (runSchedule next x j) :=
      aggregate_phi_eq D p hp a d m hdeg next hnext j (fun x => (hclean x j).1)
    have huNonneg (j : ℕ) : 0 ≤ u j :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hp0 x) (rawPhi_nonneg a _ x)
    have hu0 : u 0 ≤ B^(-1/e) := by
      rw [huEq]
      have hbase : B^(-1/e) = (d:ℝ)/4 := by
        dsimp [B]
        rw [← Real.rpow_mul (by positivity : 0 ≤ (d:ℝ)/4)]
        have hh : -e*(-1/e)=1 := by field_simp
        rw [hh,Real.rpow_one]
      rw [hbase,← mul_one ((d:ℝ)/4),← hp1,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [mul_comm ((d:ℝ)/4)]
      exact mul_le_mul_of_nonneg_left (historyPhi_le a d hdeg hbounded _) (hp0 x)
    have hdrop (j : ℕ) (x : Word ι) :
        rawPhi a (runSchedule next x (j+1)) x ≤ 
          rawPhi a (runSchedule next x j) x-spentEnergy a choose (runSchedule next x j) x := by
      let h := runSchedule next x j
      change rawPhi a (next h,recordRead (next h) x) x ≤ rawPhi a h x-spentEnergy a choose h x
      cases hs : choose h with
      | none => simpa [spentEnergy,hs] using rawPhi_mono a h (next h,recordRead (next h) x) x (hnext h)
      | some i =>
        have hi := hselect h
        rw [hs] at hi
        have hib : i ∈ next h := by
          dsimp [next]
          rw [weightedNextRead,hs]
          exact (weightedCloseSet_spec D d m hd hm c hc1 hc2 hc3 (insert i h.1)).1 (Finset.mem_insert_self _ _)
        simpa [spentEnergy,hs] using rawPhi_drop a h (next h,recordRead (next h) x) x
          (hnext h) i hi.1 hib
    have hlocal (h : History ι) (hc : Clean D h.1 d m) :
        (∑ x,cylinderMass p h.1 h.2 x*(k*(historyPhi a h)^alpha)) ≤ 
          ∑ x,cylinderMass p h.1 h.2 x*spentEnergy a choose h x := by
      have hmass : 0 ≤ ∑ x,cylinderMass p h.1 h.2 x := by
        apply Finset.sum_nonneg
        intro x _
        unfold cylinderMass
        split_ifs <;> simp [hp0 x]
      cases hs : choose h with
      | none =>
        have hi := hselect h
        rw [hs] at hi
        simp [spentEnergy,hs,hi,Real.zero_rpow (by linarith : alpha ≠ 0)]
      | some i =>
        have hi := hselect h
        rw [hs] at hi
        simp only [spentEnergy,hs]
        rw [cylinder_raw_derivative D p hp a d m hdeg h hc i hi.1,← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left hi.2 hmass
    have hrec (j : ℕ) : u (j+1) ≤ u j-k*(u j)^(e+1) := by
      have hsum : u (j+1) ≤ u j-∑ x,p x*spentEnergy a choose (runSchedule next x j) x := by
        dsimp [u]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun x _ => by
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (hdrop j x) (hp0 x)
      have hpaid := aggregate_cylinder next hnext p j
        (fun h _ => k*(historyPhi a h)^alpha) (spentEnergy a choose)
        (fun x => hlocal _ (hclean x j).1)
      have hj := rpow_jensen p (fun x => historyPhi a (runSchedule next x j)) hp0 hp1
        (fun x => historyPhi_nonneg a _) alpha halpha.le
      rw [← huEq j] at hj
      have hj' := mul_le_mul_of_nonneg_left hj hk
      rw [Finset.mul_sum] at hj'
      have hpay : k*(u j)^alpha ≤ ∑ x,p x*spentEnergy a choose (runSchedule next x j) x := by
        apply hj'.trans
        convert hpaid using 1
        apply Finset.sum_congr rfl
        intro x _
        ring
      have heq : e+1=alpha := by dsimp [e]; ring
      rw [heq]
      linarith
    have hrate := rpow_potential u k e B hk he hB huNonneg hu0 hrec t
    have hloss := aggregate_cylinder next hnext p t
      (fun h x => (poly a x-output h)^2) (fun h _ => riskCap d*historyPhi a h)
      (fun x => by
        have h := cylinder_weighted_raw_loss D p hp0 hp a d m hd hmcap hdeg _ (hclean x t)
        rw [← Finset.sum_mul]
        simpa [output,mul_assoc] using h)
    have hloss' : (∑ x,p x*(poly a x-T.eval x)^2) ≤ riskCap d*u t := by
      rw [huEq,Finset.mul_sum]
      convert hloss using 1
      · apply Finset.sum_congr rfl
        intro x _
        rw [(compiled_schedule_terminal next hnext output x t).1]
      · apply Finset.sum_congr rfl
        intro x _
        ring
    exact hloss'.trans (mul_le_mul_of_nonneg_left hrate (riskCap_nonneg d))


#print axioms weighted_schedule_rank_budget
#print axioms weighted_adaptive_spectral_restoration

end Nightfall.AdaptiveSpectralRestoration
