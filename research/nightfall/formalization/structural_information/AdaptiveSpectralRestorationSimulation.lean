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
  change ∑ j ∈ F.erase i,derivativeEnergy a j x ≤ _ at hle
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
  rw [he',← he]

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
end Nightfall.AdaptiveSpectralRestoration
