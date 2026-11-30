import AdaptiveSpectralRestorationV4Core

/-! New prefix-initialized restoration schedule and actual original-bit endpoints. -/
set_option maxHeartbeats 15000000
set_option maxRecDepth 15000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem restoration_from_prefix
    (C : Submodule K (Word ι)) (a : Coeff ι) (d m t : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hdeg : degreeLE a d)
    (hbounded : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c Kfac : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha)
    (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2 : ℕ) ≤ c) (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hK : 0 ≤ Kfac) (S : Finset ι)
    (hLoss : ∀ p : Word ι → ℝ, (∀ x,0 ≤ p x) → invariantMass C p →
      ∀ h : History ι, Clean (annihilator C) h.1 d m →
      PaidClosed (annihilator C) h.1 c →
      (∑ x,cylinderMass p h.1 h.2 x*(poly a x-historyOutput a h)^2) ≤ (∑ x,cylinderMass p h.1 h.2 x)*Kfac*historyPhi a h) :
    ∃ T : QueryTree ι,
      (∀ x,(∃ A : Finset ι, S ⊆ A ∧ T.queries x=A.card ∧
        (A.card:ℝ)-S.card ≤ (t:ℝ)+c*((dualRank (annihilator C) A:ℝ)-dualRank (annihilator C) S)) ∧
        T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ, (∀ x,0 ≤ p x) → (∑ x,p x)=1 →
        invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ Kfac*(((d:ℝ)/4)^(-(alpha-1))+
          (alpha-1)*(a0/(d:ℝ)^alpha)*(t:ℝ))^(-1/(alpha-1)) := by
  classical
  let D := annihilator C
  let k := a0/(d:ℝ)^alpha
  let e := alpha-1
  let B := ((d:ℝ)/4)^(-e)
  let choose := choosePrimary a k alpha
  let A₀ := weightedCloseSet D d m hd hm c hc1 hc2 S
  let offset : ℕ := if A₀=∅ then 0 else 1
  let regular := weightedNextRead D d m hd hm c hc1 hc2 choose
  let next : History ι → Finset ι := fun h => if h.1=∅ ∧ A₀ ≠ ∅ then A₀ else regular h
  let output := historyOutput a
  let T := compileSchedule next output (t+offset) (∅,0)
  have hd0 : 0 < d := by omega
  have hdreal : (0:ℝ) < d := by exact_mod_cast hd0
  have hk : 0 ≤ k := by
    dsimp [k]
    exact div_nonneg ha0.le (Real.rpow_nonneg hdreal.le _)
  have he : 0 < e := by dsimp [e]; linarith
  have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  have hinit := weightedCloseSet_spec D d m hd hm c hc1 hc2 S
  change S ⊆ A₀ ∧ PaidClosed D A₀ c ∧
    (A₀.card:ℝ)-S.card ≤ c*((dualRank D A₀:ℝ)-dualRank D S) at hinit
  have hnext : ∀ h,h.1 ⊆ next h := by
    intro h
    dsimp [next]
    split_ifs with hh
    · rw [hh.1]; exact Finset.empty_subset _
    · exact weightedNextRead_mono D d m hd hm c hc1 hc2 choose h
  have hstart (x : Word ι) : runSchedule next x offset=(A₀,recordRead A₀ x) := by
    by_cases hz : A₀=∅
    · simp [offset,hz,runSchedule]
      ext i; simp [recordRead]
    · simp [offset,hz,runSchedule,next]
  have hreg (h : History ι) (hh : A₀ ⊆ h.1) : next h=regular h := by
    dsimp [next]
    split_ifs with he
    · exfalso
      exact he.2 (Finset.subset_empty.mp (he.1 ▸ hh))
    · rfl
  have hbudget (x : Word ι) (j : ℕ) :
      A₀ ⊆ (runSchedule next x (j+offset)).1 ∧
      PaidClosed D (runSchedule next x (j+offset)).1 c ∧
      ((runSchedule next x (j+offset)).1.card:ℝ)-S.card ≤ (j:ℝ)+c*((dualRank D (runSchedule next x (j+offset)).1:ℝ)-dualRank D S) := by
    induction j with
    | zero => simp only [Nat.zero_add,hstart]; exact ⟨Finset.Subset.rfl,hinit.2.1,by simpa using hinit.2.2⟩
    | succ j ih =>
      rw [show j+1+offset=j+offset+1 by omega,runSchedule]
      let h := runSchedule next x (j+offset)
      have hs := weightedNextRead_spec D d m hd hm c hc1 hc2 choose h ih.2.1
      change h.1 ⊆ regular h ∧ PaidClosed D (regular h) c ∧
        ((regular h).card:ℝ)-h.1.card ≤ 1+c*((dualRank D (regular h):ℝ)-dualRank D h.1) at hs
      rw [hreg h ih.1]
      refine ⟨ih.1.trans hs.1,hs.2.1,?_⟩
      push_cast
      linarith [ih.2.2,hs.2.2]
  have hc0 : 0 ≤ c := le_trans (by positivity : (0:ℝ) ≤ ((2*d-2:ℕ):ℝ)) hc1
  have hpaid (x : Word ι) (j : ℕ) : PaidClosed D (runSchedule next x (j+offset)).1 c := (hbudget x j).2.1
  have hclean (x : Word ι) (j : ℕ) : Clean D (runSchedule next x (j+offset)).1 d m :=
    paidClosed_clean D _ d m hd hm c hc1 hc2 (hpaid x j)
  have hselect (h : History ι) :
      match choose h with
      | none => historyPhi a h=0
      | some i => i ∉ h.1 ∧ k*(historyPhi a h)^alpha ≤ influence (historyCoeff a h) i :=
    choosePrimary_spec a d hd0 hdeg hbounded a0 alpha ha0 halpha hlaw h
  refine ⟨T,?_,?_⟩
  · intro x
    have ht := compiled_schedule_terminal next hnext output x (t+offset)
    change (T.eval x=output (runSchedule next x (t+offset))) ∧ T.queries x=(runSchedule next x (t+offset)).1.card at ht
    refine ⟨⟨_,hinit.1.trans (hbudget x t).1,ht.2,(hbudget x t).2.2⟩,?_,?_⟩
    · rw [ht.2]; exact Finset.card_le_univ _
    · rw [ht.1]; exact uniform_mean_range _ (history_range a hbounded _)
  · intro p hp0 hp1 hpC
    have hp : invariantMass (annihilator D) p := by
      dsimp [D]
      rw [annihilator_involutive]
      exact hpC
    let u : ℕ → ℝ := fun j => ∑ x,p x*rawPhi a (runSchedule next x (j+offset)) x
    have huEq (j : ℕ) : u j = ∑ x,p x*historyPhi a (runSchedule next x (j+offset)) :=
      aggregate_phi_eq D p hp a d m hdeg next hnext (j+offset) (fun x => hclean x j)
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
        rawPhi a (runSchedule next x (j+1+offset)) x ≤ rawPhi a (runSchedule next x (j+offset)) x-spentEnergy a choose (runSchedule next x (j+offset)) x := by
      rw [show j+1+offset=j+offset+1 by omega,runSchedule]
      let h := runSchedule next x (j+offset)
      change rawPhi a (next h,recordRead (next h) x) x ≤ rawPhi a h x-spentEnergy a choose h x
      cases hs : choose h with
      | none => simpa [spentEnergy,hs] using rawPhi_mono a h (next h,recordRead (next h) x) x (hnext h)
      | some i =>
        have hi := hselect h
        rw [hs] at hi
        have hib : i ∈ next h := by
          rw [hreg h (hbudget x j).1]
          dsimp [regular]
          rw [weightedNextRead,hs]
          exact (weightedCloseSet_spec D d m hd hm c hc1 hc2 (insert i h.1)).1 (Finset.mem_insert_self _ _)
        simpa [spentEnergy,hs] using rawPhi_drop a h (next h,recordRead (next h) x) x
          (hnext h) i hi.1 hib
    have hlocal (h : History ι) (hc : Clean D h.1 d m) :
        (∑ x,cylinderMass p h.1 h.2 x*(k*(historyPhi a h)^alpha)) ≤ ∑ x,cylinderMass p h.1 h.2 x*spentEnergy a choose h x := by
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
      have hsum : u (j+1) ≤ u j-∑ x,p x*spentEnergy a choose (runSchedule next x (j+offset)) x := by
        dsimp [u]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun x _ => by
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (hdrop j x) (hp0 x)
      have hpaid := aggregate_cylinder next hnext p (j+offset)
        (fun h _ => k*(historyPhi a h)^alpha) (spentEnergy a choose)
        (fun x => hlocal _ (hclean x j))
      have hj := rpow_jensen p (fun x => historyPhi a (runSchedule next x (j+offset))) hp0 hp1
        (fun x => historyPhi_nonneg a _) alpha halpha.le
      rw [← huEq j] at hj
      have hj' := mul_le_mul_of_nonneg_left hj hk
      rw [Finset.mul_sum] at hj'
      have hpay : k*(u j)^alpha ≤ ∑ x,p x*spentEnergy a choose (runSchedule next x (j+offset)) x := by
        apply hj'.trans
        convert hpaid using 1
        apply Finset.sum_congr rfl
        intro x _
        ring
      have heq : e+1=alpha := by dsimp [e]; ring
      rw [heq]
      linarith
    have hrate := rpow_potential u k e B hk he hB huNonneg hu0 hrec t
    have hloss := aggregate_cylinder next hnext p (t+offset)
      (fun h x => (poly a x-output h)^2) (fun h _ => Kfac*historyPhi a h)
      (fun x => by
        have h := hLoss p hp0 hpC _ (hclean x t) (hpaid x t)
        rw [← Finset.sum_mul]
        simpa [output,mul_assoc] using h)
    have hloss' : (∑ x,p x*(poly a x-T.eval x)^2) ≤ Kfac*u t := by
      rw [huEq,Finset.mul_sum]
      convert hloss using 1
      · apply Finset.sum_congr rfl
        intro x _
        rw [(compiled_schedule_terminal next hnext output x (t+offset)).1]
      · apply Finset.sum_congr rfl
        intro x _
        ring
    exact hloss'.trans (mul_le_mul_of_nonneg_left hrate hK)


theorem restoration_prefix_error
    (C : Submodule K (Word ι)) (a : Coeff ι) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hdeg : degreeLE a d)
    (hbounded : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c Kfac tau : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha)
    (htau : 0 < tau) (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2 : ℕ) ≤ c) (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hK : 0 < Kfac) (S : Finset ι)
    (hLoss : ∀ p : Word ι → ℝ, (∀ x,0 ≤ p x) → invariantMass C p →
      ∀ h : History ι, Clean (annihilator C) h.1 d m →
      PaidClosed (annihilator C) h.1 c →
      (∑ x,cylinderMass p h.1 h.2 x*(poly a x-historyOutput a h)^2) ≤ (∑ x,cylinderMass p h.1 h.2 x)*Kfac*historyPhi a h) :
    let t := ⌈((Kfac/tau)^(alpha-1)-((d:ℝ)/4)^(-(alpha-1)))/
      ((alpha-1)*(a0/(d:ℝ)^alpha))⌉₊
    ∃ T : QueryTree ι,
      (∀ x,(∃ A : Finset ι, S ⊆ A ∧ T.queries x=A.card ∧
        (A.card:ℝ)-S.card ≤ (t:ℝ)+c*((dualRank (annihilator C) A:ℝ)-dualRank (annihilator C) S)) ∧
        T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ, (∀ x,0 ≤ p x) → (∑ x,p x)=1 →
        invariantMass C p → (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  dsimp only
  let e := alpha-1
  let k := a0/(d:ℝ)^alpha
  let B := ((d:ℝ)/4)^(-e)
  let z := Kfac/tau
  let t := ⌈(z^e-B)/(e*k)⌉₊
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hm0 : 0 < Kfac := hK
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
  have hinv : (z^e)^(-1/e) = tau/Kfac := by
    rw [← Real.rpow_mul hz.le]
    have hh : e*(-1/e)=(-1:ℝ) := by field_simp
    rw [hh,Real.rpow_neg_one]
    dsimp [z]
    field_simp
  rw [hinv] at hpow
  have hrate : Kfac*(B+e*k*(t:ℝ))^(-1/e) ≤ tau := by
    have hh := mul_le_mul_of_nonneg_left hpow hm0.le
    have heq : Kfac*(tau/Kfac)=tau := by field_simp
    exact hh.trans_eq heq
  obtain ⟨T,hT,hRisk⟩ := restoration_from_prefix C a d m t hd hm hdeg hbounded
    a0 alpha c Kfac ha0 halpha hlaw hc1 hc2 hK.le S hLoss
  refine ⟨T,hT,?_⟩
  intro p hp0 hp1 hp
  exact (hRisk p hp0 hp1 hp).trans hrate


/-- A verified weighted mode supplies the concrete cylinder bound. -/
theorem fixed_mode_prefix_error
    (C : Submodule K (Word ι)) (a : Coeff ι) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hdeg : degreeLE a d)
    (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c tau : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha) (htau : 0 < tau)
    (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2:ℕ) ≤ c) (hc2 : (d*(m+1):ℕ) ≤ c*(m:ℝ))
    (hmode : WeightedMode d m c) (S : Finset ι) :
    let t := ⌈(((riskFactor d:ℝ)/tau)^(alpha-1)-((d:ℝ)/4)^(-(alpha-1)))/
      ((alpha-1)*(a0/(d:ℝ)^alpha))⌉₊
    ∃ T : QueryTree ι,
      (∀ x,(∃ A : Finset ι, S ⊆ A ∧ T.queries x=A.card ∧
        (A.card:ℝ)-S.card ≤ (t:ℝ)+c*((dualRank (annihilator C) A:ℝ)-dualRank (annihilator C) S)) ∧
        T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ,(∀ x,0 ≤ p x) → (∑ x,p x)=1 → invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  have hK : 0 < (riskFactor d:ℝ) := by
    exact_mod_cast (show 0 < riskFactor d by unfold riskFactor; split_ifs <;> omega)
  apply restoration_prefix_error C a d m hd hm hdeg hb a0 alpha c (riskFactor d) tau
    ha0 halpha htau hlaw hc1 hc2 hK S
  intro p hp0 hp h hclean hpaid
  have hp' : invariantMass (annihilator (annihilator C)) p := by rwa [annihilator_involutive]
  have hc : 0 ≤ c := le_trans (by positivity : (0:ℝ) ≤ ((2*d-2:ℕ):ℝ)) hc1
  exact cylinder_weighted_raw_loss (annihilator C) p hp0 hp' a d m c hmode hc hdeg h hclean hpaid

noncomputable def residualProfile (D : Submodule K (Word ι)) (S : Finset ι)
    (c : ℝ) (t : ℕ) : ℕ :=
  ((univ : Finset (Finset ι)).filter (fun B => Disjoint S B ∧
      (B.card:ℝ)-c*dualRank (residual D S) B ≤ t)).sup Finset.card

theorem prefix_charge_residual (D : Submodule K (Word ι)) (S A : Finset ι)
    (hSA : S ⊆ A) (c : ℝ) (t : ℕ)
    (h : (A.card:ℝ)-S.card ≤ (t:ℝ)+c*((dualRank D A:ℝ)-dualRank D S)) :
    ∃ B : Finset ι, Disjoint S B ∧ A.card=S.card+B.card ∧
      (B.card:ℝ)-c*dualRank (residual D S) B ≤ t := by
  classical
  let B := A\S
  have hb : Disjoint S B := Finset.disjoint_left.mpr
    (fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi)
  have hu : S∪B=A := by
    ext i
    simp only [B,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (hh|hh)
      · exact hSA hh
      · exact hh.1
    · intro hh
      by_cases hi : i∈S
      · exact Or.inl hi
      · exact Or.inr ⟨hh,hi⟩
  have hr := projected_rank_identity D S B hb
  rw [hu] at hr
  have hr' : (dualRank (residual D S) B:ℝ)+dualRank D S=dualRank D A := by exact_mod_cast hr
  have hcard := Finset.card_union_of_disjoint hb
  rw [hu] at hcard
  have hc' : (A.card:ℝ)=(S.card:ℝ)+B.card := by exact_mod_cast hcard
  refine ⟨B,hb,hcard,?_⟩
  rw [← hr',hc'] at h
  linarith

theorem fixed_mode_hybrid_error
    (C : Submodule K (Word ι)) (a : Coeff ι) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hdeg : degreeLE a d)
    (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c tau : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha) (htau : 0 < tau)
    (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2:ℕ) ≤ c) (hc2 : (d*(m+1):ℕ) ≤ c*(m:ℝ))
    (hmode : WeightedMode d m c) :
    let t := ⌈(((riskFactor d:ℝ)/tau)^(alpha-1)-((d:ℝ)/4)^(-(alpha-1)))/
      ((alpha-1)*(a0/(d:ℝ)^alpha))⌉₊
    ∃ T : QueryTree ι, (∀ x, (∀ S : Finset ι,
      T.queries x ≤ S.card+residualProfile (annihilator C) S c t) ∧
      T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ,(∀ x,0 ≤ p x) → (∑ x,p x)=1 → invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  classical
  dsimp only
  let t := ⌈(((riskFactor d:ℝ)/tau)^(alpha-1)-((d:ℝ)/4)^(-(alpha-1)))/
    ((alpha-1)*(a0/(d:ℝ)^alpha))⌉₊
  let cost : Finset ι → ℕ := fun S => S.card+residualProfile (annihilator C) S c t
  obtain ⟨S,_,hmin⟩ := Finset.exists_min_image (univ : Finset (Finset ι)) cost Finset.univ_nonempty
  obtain ⟨T,hT,hRisk⟩ := fixed_mode_prefix_error C a d m hd hm hdeg hb a0 alpha c tau ha0 halpha htau hlaw hc1 hc2 hmode S
  refine ⟨T,?_,hRisk⟩
  intro x
  obtain ⟨A,hSA,hq,hcost⟩ := (hT x).1
  obtain ⟨B,hdis,hcard,hcharge⟩ := prefix_charge_residual (annihilator C) S A hSA c t hcost
  have hB : B.card ≤ residualProfile (annihilator C) S c t := by
    unfold residualProfile
    exact Finset.le_sup (f:=Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hdis,hcharge⟩)
  refine ⟨fun X => ?_,(hT x).2⟩
  exact (show T.queries x ≤ cost S by rw [hq,hcard]; exact Nat.add_le_add_left hB _).trans
    (hmin X (Finset.mem_univ X))

theorem fixed_mode_localized_error
    (C : Submodule K (Word ι)) (a : Coeff ι) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hdeg : degreeLE a d)
    (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c tau L : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha) (htau : 0 < tau)
    (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2:ℕ) ≤ c) (hc2 : (d*(m+1):ℕ) ≤ c*(m:ℝ))
    (hmode : WeightedMode d m c) (hL : 0 < L) (hLc : c < L) :
    let t := ⌈(((riskFactor d:ℝ)/tau)^(alpha-1)-((d:ℝ)/4)^(-(alpha-1)))/
      ((alpha-1)*(a0/(d:ℝ)^alpha))⌉₊
    ∃ T : QueryTree ι, (∀ x,
      T.queries x ≤ (leastCore (annihilator C) L hL).card+⌊(t:ℝ)/(1-c/L)⌋₊ ∧
      T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ,(∀ x,0 ≤ p x) → (∑ x,p x)=1 → invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  classical
  dsimp only
  let S := leastCore (annihilator C) L hL
  let t := ⌈(((riskFactor d:ℝ)/tau)^(alpha-1)-((d:ℝ)/4)^(-(alpha-1)))/
    ((alpha-1)*(a0/(d:ℝ)^alpha))⌉₊
  have hfeas := (leastCore_spec (annihilator C) L hL).2.1
  obtain ⟨T,hT,hRisk⟩ := fixed_mode_prefix_error C a d m hd hm hdeg hb a0 alpha c tau ha0 halpha htau hlaw hc1 hc2 hmode S
  refine ⟨T,?_,hRisk⟩
  intro x
  obtain ⟨A,hSA,hq,hcost⟩ := (hT x).1
  obtain ⟨B,hdis,hcard,hcharge⟩ := prefix_charge_residual (annihilator C) S A hSA c t hcost
  have hc : 0 ≤ c := le_trans (by positivity : (0:ℝ) ≤ ((2*d-2:ℕ):ℝ)) hc1
  have hdens := hfeas B hdis
  have hslack : 0 < 1-c/L := sub_pos.mpr ((div_lt_one hL).mpr hLc)
  have hB : (B.card:ℝ) ≤ (t:ℝ)/(1-c/L) := by
    have he : c*(1/L)=c/L := by ring
    have hs : 0<1-c*(1/L) := by rwa [he]
    have hch : (B.card:ℝ)≤(t:ℝ)+c*dualRank (residual (annihilator C) S) B := by linarith
    have hde : (dualRank (residual (annihilator C) S) B:ℝ)≤(1/L)*(B.card:ℝ) := by
      convert hdens using 1 <;> ring
    have hh := density_charge _ _ _ c (1/L) hc hs hch hde
    rwa [he] at hh
  have hfloor := Nat.le_floor hB
  exact ⟨by rw [hq,hcard]; exact Nat.add_le_add_left hfloor _,(hT x).2⟩

theorem fixed_mode_profile_error
    (C : Submodule K (Word ι)) (a : Coeff ι) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hdeg : degreeLE a d)
    (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c tau : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha) (htau : 0 < tau)
    (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2:ℕ) ≤ c) (hc2 : (d*(m+1):ℕ) ≤ c*(m:ℝ))
    (hmode : WeightedMode d m c) (q : ℕ)
    (hprofile : let t := ⌈(((riskFactor d:ℝ)/tau)^(alpha-1)-((d:ℝ)/4)^(-(alpha-1)))/
      ((alpha-1)*(a0/(d:ℝ)^alpha))⌉₊
      ∀ j ≤ dualRank (annihilator C) univ, (generalizedWeight (annihilator C) j:ℝ) ≤ (t:ℝ)+c*j →
        min (Fintype.card ι) ⌊(t:ℝ)+c*j⌋₊ ≤ q) :
    ∃ T : QueryTree ι,(∀ x,T.queries x ≤ q ∧ T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ,(∀ x,0 ≤ p x) → (∑ x,p x)=1 → invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  let t := ⌈(((riskFactor d:ℝ)/tau)^(alpha-1)-((d:ℝ)/4)^(-(alpha-1)))/
    ((alpha-1)*(a0/(d:ℝ)^alpha))⌉₊
  obtain ⟨T,hT,hRisk⟩ := fixed_mode_prefix_error C a d m hd hm hdeg hb a0 alpha c tau ha0 halpha htau hlaw hc1 hc2 hmode ∅
  have hc : 0 ≤ c := le_trans (by positivity : (0:ℝ) ≤ ((2*d-2:ℕ):ℝ)) hc1
  have henv := (rank_profile_envelope (annihilator C) c hc t q).2 hprofile
  refine ⟨T,?_,hRisk⟩
  intro x
  obtain ⟨A,_,hq,hcost⟩ := (hT x).1
  have hcharge : (A.card:ℝ)-c*dualRank (annihilator C) A ≤ t := by
    change (A.card:ℝ)-((∅:Finset ι).card:ℝ) ≤ (t:ℝ)+c*((dualRank (annihilator C) A:ℝ)-dualRank (annihilator C) ∅) at hcost
    simp only [Finset.card_empty,Nat.cast_zero,dualRank_empty,sub_zero] at hcost
    linarith
  exact ⟨hq ▸ henv A hcharge,(hT x).2⟩

set_option pp.fullNames true
#print axioms restoration_from_prefix
#print axioms restoration_prefix_error
#print axioms fixed_mode_prefix_error
#print axioms fixed_mode_localized_error
#print axioms fixed_mode_profile_error
#print axioms fixed_mode_hybrid_error
end Nightfall.AdaptiveSpectralRestoration
