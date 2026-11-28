import AdaptiveSpectralRestorationCoefficients
import AdaptiveSpectralRestorationTree
import AdaptiveSpectralRestorationPower

/-! Source-oblivious simulation: actual histories and finite probability
mass accounting. The only external mathematical premise is the stated
uniform-cube influence law, in Fourier coefficient normalization. -/
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def historyCoeff (a : Coeff ι) (h : History ι) : Coeff ι :=
  restrictCoeff a h.1 h.2

noncomputable def historyPhi (a : Coeff ι) (h : History ι) : ℝ :=
  ∑ i,influence (historyCoeff a h) i

noncomputable def historyOutput (a : Coeff ι) (h : History ι) : ℝ :=
  historyCoeff a h ∅

noncomputable def rawPhi (a : Coeff ι) (h : History ι) (x : Word ι) : ℝ :=
  ∑ i ∈ (univ : Finset ι)\h.1,derivativeEnergy a i x

def InfluenceLaw (ι : Type*) [Fintype ι] [DecidableEq ι]
    (d : ℕ) (a alpha : ℝ) : Prop :=
  ∀ b : Coeff ι, degreeLE b d →
    (∀ x,0 ≤ poly b x ∧ poly b x ≤ 1) →
    0 < energy b → ∃ i, a*(energy b)^alpha ≤ influence b i

theorem historyPhi_nonneg (a : Coeff ι) (h : History ι) : 0 ≤ historyPhi a h :=
  Finset.sum_nonneg fun i _ => influence_nonneg _ i

theorem history_range (a : Coeff ι) (ha : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (h : History ι) : ∀ x,0 ≤ poly (historyCoeff a h) x ∧ poly (historyCoeff a h) x ≤ 1 := by
  intro x
  unfold historyCoeff
  rw [restrict_poly]
  exact ha _

theorem history_bounds (a : Coeff ι) (d : ℕ) (hd : degreeLE a d) (h : History ι) :
    energy (historyCoeff a h) ≤ historyPhi a h ∧
    historyPhi a h ≤ (d:ℝ)*energy (historyCoeff a h) :=
  total_influence_bounds _ d (restrict_degree a h.1 h.2 d hd)

theorem historyPhi_le (a : Coeff ι) (d : ℕ) (hd : degreeLE a d)
    (ha : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1) (h : History ι) :
    historyPhi a h ≤ (d:ℝ)/4 := by
  have hh := (history_bounds a d hd h).2
  have he := uniform_energy_le _ (history_range a ha h)
  exact hh.trans (by
    have hm := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ d by positivity)
    linarith)

noncomputable def choosePrimary (a : Coeff ι) (k alpha : ℝ) (h : History ι) : Option ι :=
  if hh : ∃ i, i ∉ h.1 ∧ k*(historyPhi a h)^alpha ≤ influence (historyCoeff a h) i ∧
      0 < historyPhi a h then some hh.choose else none

theorem primary_exists (a : Coeff ι) (d : ℕ) (hd0 : 0 < d)
    (hd : degreeLE a d) (ha : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha)
    (hlaw : InfluenceLaw ι d a0 alpha) (h : History ι) (hpos : 0 < historyPhi a h) :
    ∃ i, i ∉ h.1 ∧ (a0/(d:ℝ)^alpha)*(historyPhi a h)^alpha ≤
      influence (historyCoeff a h) i ∧ 0 < historyPhi a h := by
  have hdreal : (0:ℝ) < d := by exact_mod_cast hd0
  have he := (history_bounds a d hd h).2
  have henergy : 0 < energy (historyCoeff a h) := by
    by_contra hn
    push_neg at hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hdreal.le hn
    linarith
  obtain ⟨i,hi⟩ := hlaw _ (restrict_degree a h.1 h.2 d hd)
    (history_range a ha h) henergy
  have hposi : 0 < influence (historyCoeff a h) i :=
    (mul_pos ha0 (Real.rpow_pos_of_pos henergy _)).trans_le hi
  have hiunread : i ∉ h.1 := by
    intro hir
    have hz := influence_read_zero (historyCoeff a h) h.1
      (restrict_unread a h.1 h.2) i hir
    linarith
  have hpow := Real.rpow_le_rpow hpos.le he (by linarith : 0 ≤ alpha)
  rw [Real.mul_rpow hdreal.le henergy.le] at hpow
  have hda : 0 < (d:ℝ)^alpha := Real.rpow_pos_of_pos hdreal _
  have hbound : (a0/(d:ℝ)^alpha)*(historyPhi a h)^alpha ≤ a0*(energy (historyCoeff a h))^alpha := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hda).2
    have hh := mul_le_mul_of_nonneg_left hpow ha0.le
    nlinarith
  exact ⟨i,hiunread,hbound.trans hi,hpos⟩

theorem choosePrimary_spec (a : Coeff ι) (d : ℕ) (hd0 : 0 < d)
    (hd : degreeLE a d) (ha : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha)
    (hlaw : InfluenceLaw ι d a0 alpha) (h : History ι) :
    let k := a0/(d:ℝ)^alpha
    match choosePrimary a k alpha h with
    | none => historyPhi a h = 0
    | some i => i ∉ h.1 ∧ k*(historyPhi a h)^alpha ≤ influence (historyCoeff a h) i := by
  classical
  dsimp only
  unfold choosePrimary
  split_ifs with hh
  · exact ⟨hh.choose_spec.1,hh.choose_spec.2.1⟩
  · by_contra hn
    have hp : 0 < historyPhi a h := lt_of_le_of_ne (historyPhi_nonneg a h) (Ne.symm hn)
    exact hh (primary_exists a d hd0 hd ha a0 alpha ha0 halpha hlaw h hp)

theorem rawPhi_nonneg (a : Coeff ι) (h : History ι) (x : Word ι) : 0 ≤ rawPhi a h x :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

theorem rawPhi_mono (a : Coeff ι) (h h' : History ι) (x : Word ι)
    (hs : h.1 ⊆ h'.1) : rawPhi a h' x ≤ rawPhi a h x := by
  unfold rawPhi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hia => (Finset.mem_sdiff.mp hi).2 (hs hia)⟩
  · intro i _ _
    exact sq_nonneg _

theorem rawPhi_drop (a : Coeff ι) (h h' : History ι) (x : Word ι)
    (hs : h.1 ⊆ h'.1) (i : ι) (hi : i ∉ h.1) (hi' : i ∈ h'.1) :
    rawPhi a h' x ≤ rawPhi a h x-derivativeEnergy a i x := by
  classical
  let F : Finset ι := univ\h.1
  have hF : i ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
  have hh : (univ\h'.1 : Finset ι) ⊆ F.erase i := by
    intro j hj
    have hnot := (Finset.mem_sdiff.mp hj).2
    refine Finset.mem_erase.mpr ⟨fun he => hnot (he.symm ▸ hi'),?_⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hja => hnot (hs hja)⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hh
    (fun j _ _ => sq_nonneg ((poly a x-poly a (x+Pi.single j 1))/2))
  have he := Finset.add_sum_erase F (fun j => derivativeEnergy a j x) hF
  unfold rawPhi
  change (∑ j ∈ univ\h'.1,derivativeEnergy a j x) ≤ ∑ j ∈ F.erase i,derivativeEnergy a j x at hle
  change derivativeEnergy a i x + (∑ j ∈ F.erase i,derivativeEnergy a j x) =
    ∑ j ∈ F,derivativeEnergy a j x at he
  change _ ≤ (∑ j ∈ F,derivativeEnergy a j x)-_
  linarith

/-- Conditional derivative identity for the original, unrestricted f. -/
theorem cylinder_raw_derivative (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp : invariantMass (annihilator D) p) (a : Coeff ι) (d m : ℕ)
    (hd : degreeLE a d) (h : History ι) (hc : Clean D h.1 d m)
    (i : ι) (hi : i ∉ h.1) :
    (∑ x,cylinderMass p h.1 h.2 x*derivativeEnergy a i x) =
      (∑ x,cylinderMass p h.1 h.2 x)*influence (historyCoeff a h) i := by
  classical
  have he := cylinder_derivative_eq D p hp h.1 h.2 d m hc
    (historyCoeff a h) (restrict_degree a h.1 h.2 d hd)
    (restrict_unread a h.1 h.2) i
  rw [← he]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hh : ∀ j ∈ h.1,x j=h.2 j
  · rw [show derivativeEnergy (historyCoeff a h) i x=derivativeEnergy a i x from
      derivative_restrict a h.1 h.2 x hh i hi]
  · simp [cylinderMass,hh]

theorem cylinder_raw_phi (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp : invariantMass (annihilator D) p) (a : Coeff ι) (d m : ℕ)
    (hd : degreeLE a d) (h : History ι) (hc : Clean D h.1 d m) :
    (∑ x,cylinderMass p h.1 h.2 x*rawPhi a h x) =
      (∑ x,cylinderMass p h.1 h.2 x)*historyPhi a h := by
  classical
  unfold rawPhi historyPhi
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum : (∑ i ∈ (univ : Finset ι)\h.1,
      ∑ x,cylinderMass p h.1 h.2 x*derivativeEnergy a i x) =
        ∑ i ∈ (univ : Finset ι)\h.1,
          (∑ x,cylinderMass p h.1 h.2 x)*influence (historyCoeff a h) i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact cylinder_raw_derivative D p hp a d m hd h hc i (Finset.mem_sdiff.mp hi).2
  rw [hsum]
  apply Finset.sum_subset Finset.sdiff_subset
  intro i _ hi
  have hi' : i ∈ h.1 := by
    by_contra hn
    exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
  change (∑ x,cylinderMass p h.1 h.2 x)*influence (restrictCoeff a h.1 h.2) i = 0
  rw [influence_read_zero _ h.1 (restrict_unread a h.1 h.2) i hi',mul_zero]

theorem cylinder_raw_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x,0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (a : Coeff ι) (d m : ℕ) (hd : degreeLE a d) (h : History ι)
    (hc : Clean D h.1 d m) :
    (∑ x,cylinderMass p h.1 h.2 x*(poly a x-historyOutput a h)^2)
      ≤ (∑ x,cylinderMass p h.1 h.2 x)*(m:ℝ)*historyPhi a h := by
  classical
  have hl := cylinder_coeff_loss D p hp0 hp h.1 h.2 d m hc
    (historyCoeff a h) (restrict_degree a h.1 h.2 d hd) (restrict_unread a h.1 h.2)
  have he : (∑ x,cylinderMass p h.1 h.2 x*(poly a x-historyOutput a h)^2) =
      ∑ x,cylinderMass p h.1 h.2 x*(poly (historyCoeff a h) x-historyCoeff a h ∅)^2 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hh : ∀ j ∈ h.1,x j=h.2 j
    · simp only [historyOutput,historyCoeff,restrict_poly,fixRead_of_match _ _ _ hh]
    · simp [cylinderMass,hh]
  rw [he]
  apply hl.trans
  apply mul_le_mul_of_nonneg_left (history_bounds a d hd h).1
  apply mul_nonneg
  · apply Finset.sum_nonneg
    intro x _
    unfold cylinderMass
    split_ifs <;> simp [hp0 x]
  · positivity

/-- Finite law of total expectation, without conditional probability
division and valid at zero-mass states. -/
theorem group_history {Ω H : Type*} [Fintype Ω] [Fintype H] [DecidableEq H]
    (state : Ω → H) (p : Ω → ℝ) (F : H → Ω → ℝ) :
    (∑ x,p x*F (state x) x) =
      ∑ h,∑ x,if state x=h then p x*F h x else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (state x)]
  · simp
  · intro h _ hn
    simp [Ne.symm hn]
  · simp

theorem state_mass_eq (next : History ι → Finset ι) (hnext : ∀ h,h.1 ⊆ next h)
    (p : Word ι → ℝ) (t : ℕ) (x y : Word ι) :
    (if runSchedule next y t=runSchedule next x t then p y else 0) =
      cylinderMass p (runSchedule next x t).1 (runSchedule next x t).2 y := by
  classical
  have he := schedule_cylinder next hnext x y t
  rw [schedule_record next x t]
  unfold cylinderMass
  have he' : (∀ i ∈ (runSchedule next x t).1,y i=recordRead (runSchedule next x t).1 x i) ↔
      (∀ i ∈ (runSchedule next x t).1,y i=x i) := by
    constructor <;> intro hh i hi <;> simpa [recordRead,hi] using hh i hi
  by_cases hs : runSchedule next y t = runSchedule next x t
  · have hh := he'.2 (he.mp hs)
    rw [if_pos hs,if_pos hh]
  · have hh : ¬ (∀ i ∈ (runSchedule next x t).1,y i=recordRead (runSchedule next x t).1 x i) :=
      fun h => hs (he.mpr (he'.mp h))
    rw [if_neg hs,if_neg hh]

/-- Transfer a conditional cylinder inequality to an arbitrary adaptive
schedule by partitioning its actual histories. -/
theorem aggregate_cylinder (next : History ι → Finset ι) (hnext : ∀ h,h.1 ⊆ next h)
    (p : Word ι → ℝ) (t : ℕ) (F G : History ι → Word ι → ℝ)
    (hlocal : ∀ x : Word ι,
      (∑ y,cylinderMass p (runSchedule next x t).1 (runSchedule next x t).2 y*
        F (runSchedule next x t) y) ≤
      ∑ y,cylinderMass p (runSchedule next x t).1 (runSchedule next x t).2 y*
        G (runSchedule next x t) y) :
    (∑ x,p x*F (runSchedule next x t) x) ≤ ∑ x,p x*G (runSchedule next x t) x := by
  classical
  rw [group_history (fun x => runSchedule next x t) p F,
      group_history (fun x => runSchedule next x t) p G]
  apply Finset.sum_le_sum
  intro h _
  by_cases hr : ∃ x : Word ι, runSchedule next x t=h
  · obtain ⟨x,rfl⟩ := hr
    have hconv (J : History ι → Word ι → ℝ) :
        (∑ y,if runSchedule next y t=runSchedule next x t then
          p y*J (runSchedule next x t) y else 0) =
          ∑ y,cylinderMass p (runSchedule next x t).1 (runSchedule next x t).2 y*
            J (runSchedule next x t) y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← state_mass_eq next hnext p t x y]
      split_ifs <;> simp
    rw [hconv F,hconv G]
    exact hlocal x
  · have hn : ∀ x : Word ι, runSchedule next x t≠h := fun x hx => hr ⟨x,hx⟩
    simp [hn]

#print axioms primary_exists
#print axioms choosePrimary_spec
#print axioms rawPhi_drop
#print axioms cylinder_raw_derivative
#print axioms cylinder_raw_phi
#print axioms cylinder_raw_loss
#print axioms group_history
#print axioms aggregate_cylinder

noncomputable def spentEnergy (a : Coeff ι) (choose : History ι → Option ι)
    (h : History ι) (x : Word ι) : ℝ :=
  match choose h with
  | none => 0
  | some i => derivativeEnergy a i x

theorem aggregate_phi_eq (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp : invariantMass (annihilator D) p) (a : Coeff ι) (d m : ℕ)
    (hd : degreeLE a d) (next : History ι → Finset ι) (hnext : ∀ h,h.1 ⊆ next h)
    (t : ℕ) (hc : ∀ x,Clean D (runSchedule next x t).1 d m) :
    (∑ x,p x*rawPhi a (runSchedule next x t) x) =
      ∑ x,p x*historyPhi a (runSchedule next x t) := by
  apply le_antisymm
  · apply aggregate_cylinder next hnext p t (rawPhi a) (fun h _ => historyPhi a h)
    intro x
    rw [cylinder_raw_phi D p hp a d m hd _ (hc x),Finset.sum_mul]
  · apply aggregate_cylinder next hnext p t (fun h _ => historyPhi a h) (rawPhi a)
    intro x
    rw [cylinder_raw_phi D p hp a d m hd _ (hc x),Finset.sum_mul]

/-- The fixed-round form is stronger than the error-target statement:
it gives a single source-oblivious tree with a uniform risk bound for every
invariant probability law and a pathwise bound on actual original-bit queries. -/
theorem adaptive_spectral_restoration
    (C : Submodule K (Word ι)) (a : Coeff ι) (d m t : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hdeg : degreeLE a d)
    (hbounded : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c rho : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha)
    (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2 : ℕ) ≤ c) (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hslack : c*rho < 1)
    (hdensity : ∀ A : Finset ι, (dualRank (annihilator C) A:ℝ) ≤ rho*A.card) :
    ∃ T : QueryTree ι,
      (∀ x,(T.queries x:ℝ) ≤ (t:ℝ)/(1-c*rho) ∧
        T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ, (∀ x,0 ≤ p x) → (∑ x,p x)=1 →
        invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤
        (m:ℝ)*(((d:ℝ)/4)^(-(alpha-1))+
          (alpha-1)*(a0/(d:ℝ)^alpha)*(t:ℝ))^(-1/(alpha-1)) := by
  classical
  let D := annihilator C
  let k := a0/(d:ℝ)^alpha
  let e := alpha-1
  let B := ((d:ℝ)/4)^(-e)
  let choose := choosePrimary a k alpha
  let next := nextRead D d m hd hm c hc1 hc2 choose
  let output := historyOutput a
  let T := compileSchedule next output t (∅,0)
  have hd0 : 0 < d := by omega
  have hdreal : (0:ℝ) < d := by exact_mod_cast hd0
  have hk : 0 ≤ k := by
    dsimp [k]
    exact div_nonneg ha0.le (Real.rpow_nonneg hdreal.le _)
  have he : 0 < e := by dsimp [e]; linarith
  have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  have hnext : ∀ h,h.1 ⊆ next h := nextRead_mono D d m hd hm c hc1 hc2 choose
  have hbudget (x : Word ι) (j : ℕ) :=
    schedule_rank_budget D d m hd hm c rho hc1 hc2 hslack hdensity choose x j
  have hclean (x : Word ι) (j : ℕ) : Clean D (runSchedule next x j).1 d m :=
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
      aggregate_phi_eq D p hp a d m hdeg next hnext j (fun x => hclean x j)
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
          rw [nextRead,hs]
          exact (closeSet_spec D d m hd hm c hc1 hc2 (insert i h.1)).1 (Finset.mem_insert_self _ _)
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
        (fun x => hlocal _ (hclean x j))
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
      (fun h x => (poly a x-output h)^2) (fun h _ => (m:ℝ)*historyPhi a h)
      (fun x => by
        have h := cylinder_raw_loss D p hp0 hp a d m hdeg _ (hclean x t)
        rw [← Finset.sum_mul]
        simpa [output,mul_assoc] using h)
    have hloss' : (∑ x,p x*(poly a x-T.eval x)^2) ≤ (m:ℝ)*u t := by
      rw [huEq,Finset.mul_sum]
      convert hloss using 1
      · apply Finset.sum_congr rfl
        intro x _
        rw [(compiled_schedule_terminal next hnext output x t).1]
      · apply Finset.sum_congr rfl
        intro x _
        ring
    exact hloss'.trans (mul_le_mul_of_nonneg_left hrate (by positivity))

#print axioms aggregate_phi_eq
#print axioms adaptive_spectral_restoration


/-- The exact error-target theorem, with the sharper primary budget.
Natural ceiling is zero for negative arguments, automatically handling
the zero-round case in v0.2. -/
theorem adaptive_spectral_restoration_error
    (C : Submodule K (Word ι)) (a : Coeff ι) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hdeg : degreeLE a d)
    (hbounded : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c rho tau : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha)
    (htau : 0 < tau) (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2 : ℕ) ≤ c) (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hslack : c*rho < 1)
    (hdensity : ∀ A : Finset ι, (dualRank (annihilator C) A:ℝ) ≤ rho*A.card) :
    let t := ⌈(((m:ℝ)/tau)^(alpha-1)-((d:ℝ)/4)^(-(alpha-1)))/
      ((alpha-1)*(a0/(d:ℝ)^alpha))⌉₊
    ∃ T : QueryTree ι,
      (∀ x,(T.queries x:ℝ) ≤ (t:ℝ)/(1-c*rho) ∧
        T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ, (∀ x,0 ≤ p x) → (∑ x,p x)=1 →
        invariantMass C p → (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  dsimp only
  let e := alpha-1
  let k := a0/(d:ℝ)^alpha
  let B := ((d:ℝ)/4)^(-e)
  let z := (m:ℝ)/tau
  let t := ⌈(z^e-B)/(e*k)⌉₊
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : 0 < e := by dsimp [e]; linarith
  have hk : 0 < k := div_pos ha0 (Real.rpow_pos_of_pos hd0 _)
  have hz : 0 < z := div_pos hm0 htau
  have ht := Nat.le_ceil ((z^e-B)/(e*k))
  change (z^e-B)/(e*k) ≤ (t:ℝ) at ht
  have hbase : z^e ≤ B+e*k*(t:ℝ) := by
    have hh := (div_le_iff₀ (mul_pos he hk)).mp ht
    linarith
  have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hz e) hbase
    (show -1/e ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) he.le)
  have hinv : (z^e)^(-1/e) = tau/(m:ℝ) := by
    rw [← Real.rpow_mul hz.le]
    have hh : e*(-1/e)=(-1:ℝ) := by field_simp
    rw [hh,Real.rpow_neg_one]
    dsimp [z]
    field_simp
  rw [hinv] at hpow
  have hrate : (m:ℝ)*(B+e*k*(t:ℝ))^(-1/e) ≤ tau := by
    have hh := mul_le_mul_of_nonneg_left hpow hm0.le
    have heq : (m:ℝ)*(tau/(m:ℝ))=tau := by field_simp
    exact hh.trans_eq heq
  obtain ⟨T,hT,hRisk⟩ := adaptive_spectral_restoration C a d m t hd hm hdeg hbounded
    a0 alpha c rho ha0 halpha hlaw hc1 hc2 hslack hdensity
  refine ⟨T,hT,?_⟩
  intro p hp0 hp1 hp
  exact (hRisk p hp0 hp1 hp).trans hrate

#print axioms adaptive_spectral_restoration_error

end Nightfall.AdaptiveSpectralRestoration
