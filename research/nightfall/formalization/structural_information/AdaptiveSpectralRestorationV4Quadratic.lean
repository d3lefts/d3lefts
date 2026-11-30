import AdaptiveSpectralRestorationV4Simulation

/-! The variable quadratic mode: exact reciprocal weights, including odd m. -/
set_option maxHeartbeats 15000000
set_option maxRecDepth 15000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem quadratic_mode_charge (m : ℕ) (hm : 2 ≤ m) :
    (0:ℝ) ≤ 2+2/(m:ℝ) ∧ (2:ℝ) ≤ 2+2/(m:ℝ) ∧
    ((2*(m+1):ℕ):ℝ) ≤ (2+2/(m:ℝ))*(m:ℝ) := by
  have hpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨by positivity,by linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) hpos.le],?_⟩
  push_cast
  have he : 2/(m:ℝ)*(m:ℝ)=2 := by field_simp
  linarith [he]

theorem quadratic_mixed_fiber_card (D : Submodule K (Word ι)) (A : Finset ι)
    (m : ℕ) (hm : 2 ≤ m) (c : ℝ) (hmode : c=2+2/(m:ℝ))
    (hclean : Clean D A 2 m) (hpaid : PaidClosed D A c)
    (F : Finset (Finset ι)) (hF : ∀ S ∈ F,S.card ≤ 2 ∧ Disjoint A S ∧ S.Nonempty)
    (S0 : Finset ι) (h0 : S0∈F) (hsingle : S0.card=1) :
    (F.filter (fun T => indicator T-indicator S0∈residual D A)).card+1 ≤ m := by
  classical
  let G := F.filter (fun T => indicator T-indicator S0∈residual D A)
  have hG0 : S0∈G := by simp [G,h0]
  let H := G.erase S0
  have hHcard : H.card+1=G.card := by
    dsimp [H]
    rw [Finset.card_erase_of_mem hG0]
    have hh := Finset.card_pos.mpr ⟨S0,hG0⟩
    omega
  by_contra hn
  change ¬ G.card+1 ≤ m at hn
  have hrpos : 0 < H.card := by omega
  let S : H → Finset ι := fun j => j.val
  have hh (j : H) : S j∈F ∧ indicator (S j)-indicator S0∈residual D A :=
    Finset.mem_filter.mp (Finset.mem_of_mem_erase j.property)
  have hbase (j : H) : Disjoint S0 (S j) :=
    (fiber_disjoint D A 2 hclean.1 (S j) S0 (hF _ (hh j).1).1 (hF _ h0).1
      (Finset.ne_of_mem_erase j.property) (hh j).2).symm
  have hpair (j k : H) (hjk : j ≠ k) : Disjoint (S j) (S k) := by
    apply fiber_disjoint D A 2 hclean.1 (S j) (S k) (hF _ (hh j).1).1
      (hF _ (hh k).1).1 (fun he => hjk (Subtype.ext he))
    have he := (residual D A).sub_mem (hh j).2 (hh k).2
    have heq : indicator (S j)-indicator S0-(indicator (S k)-indicator S0)=
        indicator (S j)-indicator (S k) := by abel
    rwa [heq] at he
  obtain ⟨B,hAB,hB,hr⟩ := disjoint_fiber_repair_exact D A S0 S 2 (hF _ h0).1
    (fun j => (hF _ (hh j).1).1) (fun j => (hF _ (hh j).1).2.2)
    (fun j => (hF _ (hh j).1).2.1) hbase hpair (fun j => (hh j).2)
  have hr' : dualRank D A+H.card ≤ dualRank D B := by simpa using hr
  have hsum : (∑ j : H,(S j).card) ≤ 2*H.card := by
    calc
      _ ≤ ∑ _j : H,2 := Finset.sum_le_sum fun j _ => (hF _ (hh j).1).1
      _ = _ := by simp [Nat.mul_comm]
  have hb : B.card ≤ A.card+1+2*H.card := by omega
  have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have htwo : (m:ℝ) ≤ 2*(H.card:ℝ) := by exact_mod_cast (show m ≤ 2*H.card by omega)
  have hdiv : (1:ℝ) ≤ 2*(H.card:ℝ)/m := (le_div_iff₀ hmR).mpr (by linarith)
  have hc : 0 ≤ c := by rw [hmode]; positivity
  have hcost : (1:ℝ)+2*(H.card:ℝ) ≤ c*(H.card:ℝ) := by
    rw [hmode]
    have he : (2+2/(m:ℝ))*(H.card:ℝ)=2*(H.card:ℝ)+2*(H.card:ℝ)/m := by ring
    rw [he]
    linarith
  have hbR : (B.card:ℝ) ≤ (A.card:ℝ)+1+2*(H.card:ℝ) := by exact_mod_cast hb
  have hrR : (dualRank D A:ℝ)+(H.card:ℝ) ≤ dualRank D B := by exact_mod_cast hr'
  have hpay := mul_le_mul_of_nonneg_left (show (H.card:ℝ) ≤ (dualRank D B:ℝ)-dualRank D A by linarith) hc
  apply hpaid
  refine ⟨B,hAB,?_,by linarith⟩
  intro he
  subst B
  omega

theorem quadratic_reciprocal_row (D : Submodule K (Word ι)) (A : Finset ι)
    (m : ℕ) (hm : 2 ≤ m) (c : ℝ) (hmode : c=2+2/(m:ℝ))
    (hclean : Clean D A 2 m) (hpaid : PaidClosed D A c)
    (F : Finset (Finset ι)) (hF : ∀ S ∈ F,S.card ≤ 2 ∧ Disjoint A S ∧ S.Nonempty)
    (S0 : Finset ι) (h0 : S0∈F) :
    (∑ T ∈ F.filter (fun T => indicator T-indicator S0∈residual D A), (T.card:ℝ)⁻¹) ≤ (m:ℝ)/2 := by
  classical
  let G := F.filter (fun T => indicator T-indicator S0∈residual D A)
  have hG0 : S0∈G := by simp [G,h0]
  have hmem (T : Finset ι) (hT : T∈G) : T∈F ∧ indicator T-indicator S0∈residual D A :=
    Finset.mem_filter.mp hT
  have hcard : G.card ≤ m := clean_fiber_card D A 2 m hclean F
    (fun S hS => ⟨(hF S hS).1,(hF S hS).2.1⟩) S0 h0
  have hsame (U : Finset ι) (hU : U∈G) :
      F.filter (fun T => indicator T-indicator U∈residual D A)=G := by
    ext T
    simp only [G,Finset.mem_filter]
    constructor
    · rintro ⟨hT,hTU⟩
      refine ⟨hT,?_⟩
      have h := (residual D A).add_mem hTU (hmem U hU).2
      convert h using 1 <;> abel
    · rintro ⟨hT,hT0⟩
      refine ⟨hT,?_⟩
      have h := (residual D A).sub_mem hT0 (hmem U hU).2
      convert h using 1 <;> abel
  by_cases hsingle : ∃ U∈G,U.card=1
  · obtain ⟨U,hU,hU1⟩ := hsingle
    have hmixed := quadratic_mixed_fiber_card D A m hm c hmode hclean hpaid F hF U (hmem U hU).1 hU1
    rw [hsame U hU] at hmixed
    have hother (T : Finset ι) (hT : T∈G.erase U) : T.card=2 := by
      have hTG := Finset.mem_of_mem_erase hT
      have hrel : indicator T-indicator U∈residual D A := by
        have h := (residual D A).sub_mem (hmem T hTG).2 (hmem U hU).2
        convert h using 1 <;> abel
      have hh := pair_card_lower D A 2 hclean.1 U T
        (Ne.symm (Finset.ne_of_mem_erase hT)) hrel
      have ht := (hF T (hmem T hTG).1).1
      omega
    change (∑ T∈G,(T.card:ℝ)⁻¹) ≤ _
    rw [← Finset.add_sum_erase _ _ hU,hU1]
    have hs : (∑ T∈G.erase U,(T.card:ℝ)⁻¹)=((G.erase U).card:ℝ)/2 := by
      calc
        _ = ∑ _T∈G.erase U,(1:ℝ)/2 := by
          apply Finset.sum_congr rfl
          intro T ht
          rw [hother T ht]
          norm_num
        _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]
    rw [hs]
    have hcardE : (G.erase U).card+1=G.card := by
      rw [Finset.card_erase_of_mem hU]
      have hpos := Finset.card_pos.mpr ⟨U,hU⟩
      omega
    have hreal : ((G.erase U).card:ℝ)+2 ≤ m := by
      exact_mod_cast (show (G.erase U).card+2 ≤ m by omega)
    norm_num
    linarith
  · have hother (T : Finset ι) (hT : T∈G) : T.card=2 := by
      have hpos := Finset.card_pos.mpr (hF T (hmem T hT).1).2.2
      have ht := (hF T (hmem T hT).1).1
      have hn : T.card ≠ 1 := fun he => hsingle ⟨T,hT,he⟩
      omega
    change (∑ T∈G,(T.card:ℝ)⁻¹) ≤ _
    have hs : (∑ T∈G,(T.card:ℝ)⁻¹)=(G.card:ℝ)/2 := by
      calc
        _ = ∑ _T∈G,(1:ℝ)/2 := by
          apply Finset.sum_congr rfl
          intro T ht
          rw [hother T ht]
          norm_num
        _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]
    rw [hs]
    have hr : (G.card:ℝ) ≤ m := by exact_mod_cast hcard
    linarith

/-- Weighted Gram bound, using reciprocal weights instead of an integer row
cap. This also handles odd quadratic modes without rounding K upward. -/
theorem gram_reciprocal_weighted {J : Type*} [DecidableEq J]
    (F : Finset J) (R : J → J → Prop) [DecidableRel R]
    (a : J → ℝ) (G : J → J → ℝ) (mass Kfac : ℝ) (w : J → ℝ)
    (hmass : 0 ≤ mass) (hw : ∀ i∈F,0 < w i)
    (hsym : ∀ i j,R i j ↔ R j i)
    (hrow : ∀ i∈F, (∑ j∈F.filter (R i),(w j)⁻¹) ≤ Kfac)
    (habs : ∀ i∈F,∀ j∈F,|G i j| ≤ mass)
    (hzero : ∀ i∈F,∀ j∈F,¬R i j → G i j=0) :
    (∑ i∈F,∑ j∈F,a i*a j*G i j) ≤ mass*Kfac*(∑ i∈F,w i*(a i)^2) := by
  classical
  let b := fun i j => w i*(a i)^2*(w j)⁻¹
  have hterm (i j : J) (hi : i∈F) (hj : j∈F) :
      a i*a j*G i j ≤ if R i j then mass*(b i j+b j i)/2 else 0 := by
    by_cases h : R i j
    · rw [if_pos h]
      have hwi := hw i hi
      have hwj := hw j hj
      have hpair : |a i| * |a j| ≤ (b i j+b j i)/2 := by
        by_contra hn
        have hbad := mul_lt_mul_of_pos_right (lt_of_not_ge hn) (mul_pos hwi hwj)
        have he : (b i j+b j i)/2*(w i*w j)=
            ((w i * |a i|)^2+(w j * |a j|)^2)/2 := by
          dsimp [b]
          rw [mul_pow,mul_pow,sq_abs,sq_abs]
          field_simp [ne_of_gt hwi,ne_of_gt hwj] <;> ring
        rw [he] at hbad
        nlinarith [sq_nonneg (w i * |a i|-w j * |a j|)]
      calc
        _ ≤ |a i*a j*G i j| := le_abs_self _
        _ = |a i| * |a j| * |G i j| := by rw [abs_mul,abs_mul]
        _ ≤ |a i| * |a j| * mass := mul_le_mul_of_nonneg_left (habs i hi j hj) (by positivity)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hpair hmass]
    · rw [if_neg h,hzero i hi j hj h,mul_zero]
  have hsum := Finset.sum_le_sum (fun i hi =>
    Finset.sum_le_sum (fun j hj => hterm i j hi hj))
  have hA : (∑ i∈F,∑ j∈F,if R i j then b i j else 0) ≤ Kfac*(∑ i∈F,w i*(a i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_filter]
    dsimp [b]
    rw [← Finset.mul_sum]
    rw [mul_comm Kfac]
    exact mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg (hw i hi).le (sq_nonneg _))
  have hB : (∑ i∈F,∑ j∈F,if R i j then b j i else 0)=
      ∑ i∈F,∑ j∈F,if R i j then b i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : R i j
    · simp [h,(hsym i j).mp h]
    · have hn : ¬R j i := fun he => h ((hsym j i).mp he)
      simp [h,hn]
  have heq : (∑ i∈F,∑ j∈F,if R i j then mass*(b i j+b j i)/2 else 0)=
      mass/2*((∑ i∈F,∑ j∈F,if R i j then b i j else 0)+
        (∑ i∈F,∑ j∈F,if R i j then b j i else 0)) := by
    rw [mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : R i j <;> simp [h] <;> ring
  rw [heq,hB] at hsum
  have h := mul_le_mul_of_nonneg_left hA hmass
  nlinarith

theorem cylinder_variable_quad_spectral_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (A : Finset ι) (h : Word ι) (m : ℕ) (hm : 2 ≤ m) (c : ℝ) (hmode : c=2+2/(m:ℝ)) (hc0 : 0 ≤ c)
    (hc : Clean D A 2 m) (hpaid : PaidClosed D A c)
    (F : Finset (Finset ι)) (hF : ∀ S ∈ F, S.card ≤ 2 ∧ Disjoint A S ∧ S.Nonempty)
    (a : Finset ι → ℝ) :
    (∑ x, cylinderMass p A h x*(∑ S ∈ F,a S*character (indicator S) x)^2) ≤ (∑ x,cylinderMass p A h x)*((m:ℝ)/2)*(∑ S ∈ F,(S.card:ℝ)*(a S)^2) := by
  classical
  let p' := cylinderMass p A h
  have hp' : ∀ x, 0 ≤ p' x := by
    intro x
    unfold p' cylinderMass
    split_ifs <;> simp [hp0 x]
  let R : Finset ι → Finset ι → Prop := fun S T => indicator T-indicator S ∈ residual D A
  let G : Finset ι → Finset ι → ℝ := fun S T => gram p' (indicator S) (indicator T)
  have hsym (S T : Finset ι) : R S T ↔ R T S := by
    change indicator T-indicator S ∈ residual D A ↔ indicator S-indicator T ∈ residual D A
    constructor <;> intro hh
    · have he := (residual D A).neg_mem hh
      simpa [neg_sub] using he
    · have he := (residual D A).neg_mem hh
      simpa [neg_sub] using he
  have hcard : ∀ S ∈ F, (∑ T∈F.filter (R S),(T.card:ℝ)⁻¹) ≤ (m:ℝ)/2 :=
    fun S hS => quadratic_reciprocal_row D A m hm c hmode hc hpaid F hF S hS
  have hzero (S : Finset ι) (hS : S ∈ F) (T : Finset ι) (hT : T ∈ F) (hn : ¬R S T) :
      G S T = 0 := by
    exact cylinder_gram_zero D p hp A h S T (hF S hS).2.1 (hF T hT).2.1
      (fun he => hn ((hsym T S).mp he))
  have hb := gram_reciprocal_weighted F R a G (∑ x,p' x) ((m:ℝ)/2) (fun S => (S.card:ℝ))
    (Finset.sum_nonneg fun x _ => hp' x)
    (fun S hS => by exact_mod_cast Finset.card_pos.mpr (hF S hS).2.2) hsym hcard
    (fun S _ T _ => gram_abs p' hp' (indicator S) (indicator T)) hzero
  have heq : (∑ x,p' x*(∑ S ∈ F,a S*character (indicator S) x)^2) =
      ∑ S ∈ F,∑ T ∈ F,a S*a T*G S T := by
    calc
      _ = ∑ x,∑ S ∈ F,∑ T ∈ F,
          a S*a T*(p' x*character (indicator S) x*character (indicator T) x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [pow_two,Finset.sum_mul,Finset.mul_sum]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        apply Finset.sum_congr rfl
        intro T _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro T _
        simp [G,gram,Finset.mul_sum]
  exact heq.le.trans hb


theorem cylinder_variable_quad_coeff_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (A : Finset ι) (h : Word ι) (m : ℕ) (hm : 2 ≤ m) (c : ℝ)
    (hmode : c=2+2/(m:ℝ)) (hc0 : 0 ≤ c) (hc : Clean D A 2 m)
    (hpaid : PaidClosed D A c) (a : Coeff ι) (hd : degreeLE a 2) (hu : unreadCoeffs a A) :
    (∑ x,cylinderMass p A h x*(poly a x-a ∅)^2) ≤ (∑ x,cylinderMass p A h x)*((m:ℝ)/2)*(∑ i,influence a i) := by
  classical
  let F : Finset (Finset ι) := univ.erase ∅
  have hf : ∀ S ∈ active a F, S.card ≤ 2 ∧ Disjoint A S ∧ S.Nonempty := by
    intro S hS
    have hh := active_support a A 2 hd hu F S hS
    have hm := active_subset a F hS
    exact ⟨hh.1,hh.2,Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hm)⟩
  have hb := cylinder_variable_quad_spectral_loss D p hp0 hp A h m hm c hmode hc0 hc hpaid
    (active a F) hf a
  simp only [active_sum] at hb
  rw [total_influence]
  have hsum : (∑ S ∈ active a F,(S.card:ℝ)*(a S)^2) ≤ ∑ S : Finset ι,(S.card:ℝ)*(a S)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg ((active_subset a F).trans (Finset.subset_univ F))
      (fun S _ _ => by positivity)
  have hmass : 0 ≤ ∑ x,cylinderMass p A h x := by
    apply Finset.sum_nonneg
    intro x _
    unfold cylinderMass
    split_ifs <;> simp [hp0 x]
  simpa only [poly_centered, F] using
    hb.trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg hmass (by positivity)))

theorem cylinder_variable_quad_raw_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x,0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (a : Coeff ι) (m : ℕ) (hm : 2 ≤ m) (c : ℝ) (hmode : c=2+2/(m:ℝ)) (hc0 : 0 ≤ c) (hd : degreeLE a 2) (h : History ι)
    (hc : Clean D h.1 2 m) (hpaid : PaidClosed D h.1 c) :
    (∑ x,cylinderMass p h.1 h.2 x*(poly a x-historyOutput a h)^2) ≤ (∑ x,cylinderMass p h.1 h.2 x)*((m:ℝ)/2)*historyPhi a h := by
  classical
  have hl := cylinder_variable_quad_coeff_loss D p hp0 hp h.1 h.2 m hm c hmode hc0 hc hpaid
    (historyCoeff a h) (restrict_degree a h.1 h.2 2 hd) (restrict_unread a h.1 h.2)
  have he : (∑ x,cylinderMass p h.1 h.2 x*(poly a x-historyOutput a h)^2) =
      ∑ x,cylinderMass p h.1 h.2 x*(poly (historyCoeff a h) x-historyCoeff a h ∅)^2 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hh : ∀ j ∈ h.1,x j=h.2 j
    · simp only [historyOutput,historyCoeff,restrict_poly,fixRead_of_match _ _ _ hh]
    · simp [cylinderMass,hh]
  rw [he]
  exact hl


/-- Actual tree, arbitrary prefix and exact quadratic error-target rounds.
The fixed weighted m=4 theorem is not replayed. -/
theorem variable_quadratic_prefix_error
    (C : Submodule K (Word ι)) (a : Coeff ι) (m : ℕ) (hm : 2 ≤ m)
    (hd : degreeLE a 2) (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (hlaw : InfluenceLaw ι 2 (4/105.42) 2) (tau : ℝ) (htau : 0 < tau)
    (S : Finset ι) :
    let c : ℝ := 2+2/(m:ℝ)
    let t := ⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊
    ∃ T : QueryTree ι,
      (∀ x,(∃ A : Finset ι,S ⊆ A ∧ T.queries x=A.card ∧
        (A.card:ℝ)-S.card ≤ (t:ℝ)+c*((dualRank (annihilator C) A:ℝ)-dualRank (annihilator C) S)) ∧
        T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ,(∀ x,0 ≤ p x) → (∑ x,p x)=1 → invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  classical
  dsimp only
  let c : ℝ := 2+2/(m:ℝ)
  let t := ⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊
  have hc := quadratic_mode_charge m hm
  have hc1 : ((2*2-2:ℕ):ℝ) ≤ c := by norm_num; exact hc.2.1
  have hc2 : ((2*(m+1):ℕ):ℝ) ≤ c*(m:ℝ) := hc.2.2
  have hK : 0 < (m:ℝ)/2 := by positivity
  have hround : (((((m:ℝ)/2)/tau)^((2:ℝ)-1)-((2:ℝ)/4)^(-((2:ℝ)-1)))/
        (((2:ℝ)-1)*(4/105.42/(2:ℝ)^(2:ℝ)))) =
        105.42*((m:ℝ)/(2*tau)-2) := by
    norm_num [Real.rpow_natCast,Real.rpow_neg_one] <;> ring
  have h := restoration_prefix_error C a 2 m (by omega) (by omega) hd hb
    (4/105.42) 2 c ((m:ℝ)/2) tau (by norm_num) (by norm_num) htau hlaw hc1 hc2 hK S
    (by
      intro p hp0 hp h hclean hpaid
      have hp' : invariantMass (annihilator (annihilator C)) p := by rwa [annihilator_involutive]
      exact cylinder_variable_quad_raw_loss (annihilator C) p hp0 hp' a m hm c rfl hc.1 hd h hclean hpaid)
  dsimp only at h
  simp only [Nat.cast_ofNat] at h
  rw [hround] at h
  exact h

theorem variable_quadratic_density_error
    (C : Submodule K (Word ι)) (a : Coeff ι) (m : ℕ) (hm : 2 ≤ m)
    (hd : degreeLE a 2) (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (hlaw : InfluenceLaw ι 2 (4/105.42) 2) (tau rho : ℝ) (htau : 0 < tau)
    (hslack : (2+2/(m:ℝ))*rho < 1)
    (hdensity : ∀ A : Finset ι,(dualRank (annihilator C) A:ℝ) ≤ rho*A.card) :
    ∃ T : QueryTree ι,(∀ x,
      T.queries x ≤ ⌊(⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊:ℝ)/(1-(2+2/(m:ℝ))*rho)⌋₊ ∧
      T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ,(∀ x,0 ≤ p x) → (∑ x,p x)=1 → invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  let c : ℝ := 2+2/(m:ℝ)
  let t := ⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊
  obtain ⟨T,hT,hRisk⟩ := variable_quadratic_prefix_error C a m hm hd hb hlaw tau htau ∅
  refine ⟨T,?_,hRisk⟩
  intro x
  obtain ⟨A,_,hq,hcost⟩ := (hT x).1
  have hc := (quadratic_mode_charge m hm).1
  have hcharge : (A.card:ℝ) ≤ (t:ℝ)+c*dualRank (annihilator C) A := by
    change (A.card:ℝ)-((∅:Finset ι).card:ℝ) ≤ (t:ℝ)+c*((dualRank (annihilator C) A:ℝ)-dualRank (annihilator C) ∅) at hcost
    simpa only [Finset.card_empty,Nat.cast_zero,dualRank_empty,sub_zero] using hcost
  have hh := density_charge (A.card:ℝ) (dualRank (annihilator C) A) t c rho hc
    (sub_pos.mpr hslack) hcharge (hdensity A)
  exact ⟨hq ▸ Nat.le_floor hh,(hT x).2⟩

theorem quadratic_mode_covers_half (rho : ℝ) (hr : rho < 1/2) :
    ∃ m : ℕ,2 ≤ m ∧ (2+2/(m:ℝ))*rho < 1 := by
  by_cases hn : rho ≤ 0
  · refine ⟨2,by omega,?_⟩
    norm_num
    linarith
  · have hpos : 0 < 1-2*rho := by linarith
    obtain ⟨m,hm⟩ := exists_nat_gt (max (2:ℝ) (2*rho/(1-2*rho)))
    have hm2 : (2:ℝ) < m := (le_max_left _ _).trans_lt hm
    have hm0 : (0:ℝ) < m := by linarith
    have hratio : 2*rho/(1-2*rho) < (m:ℝ) := (le_max_right _ _).trans_lt hm
    have hmul := (div_lt_iff₀ hpos).mp hratio
    refine ⟨m,by exact_mod_cast hm2.le,?_⟩
    by_contra hn
    have hbad := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hm0.le
    have he : (2+2/(m:ℝ))*rho*(m:ℝ)=2*rho*(m:ℝ)+2*rho := by
      field_simp [ne_of_gt hm0] <;> ring
    rw [one_mul,he] at hbad
    nlinarith

theorem variable_quadratic_hybrid_error
    (C : Submodule K (Word ι)) (a : Coeff ι) (m : ℕ) (hm : 2 ≤ m)
    (hdeg : degreeLE a 2) (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (hlaw : InfluenceLaw ι 2 (4/105.42) 2) (tau : ℝ) (htau : 0 < tau) :
    let c : ℝ := 2+2/(m:ℝ)
    let t := ⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊
    ∃ T : QueryTree ι, (∀ x, (∀ S : Finset ι,
      T.queries x ≤ S.card+residualProfile (annihilator C) S c t) ∧
      T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ,(∀ x,0 ≤ p x) → (∑ x,p x)=1 → invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  classical
  dsimp only
  let c : ℝ := 2+2/(m:ℝ)
  let t := ⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊
  let cost : Finset ι → ℕ := fun S => S.card+residualProfile (annihilator C) S c t
  obtain ⟨S,_,hmin⟩ := Finset.exists_min_image (univ : Finset (Finset ι)) cost Finset.univ_nonempty
  obtain ⟨T,hT,hRisk⟩ := variable_quadratic_prefix_error C a m hm hdeg hb hlaw tau htau S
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

theorem variable_quadratic_localized_error
    (C : Submodule K (Word ι)) (a : Coeff ι) (m : ℕ) (hm : 2 ≤ m)
    (hdeg : degreeLE a 2) (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (hlaw : InfluenceLaw ι 2 (4/105.42) 2) (tau L : ℝ) (htau : 0 < tau)
    (hL : 0 < L) (hLc : 2+2/(m:ℝ) < L) :
    let c : ℝ := 2+2/(m:ℝ)
    let t := ⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊
    ∃ T : QueryTree ι, (∀ x,
      T.queries x ≤ (leastCore (annihilator C) L hL).card+⌊(t:ℝ)/(1-c/L)⌋₊ ∧
      T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ,(∀ x,0 ≤ p x) → (∑ x,p x)=1 → invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  classical
  dsimp only
  let S := leastCore (annihilator C) L hL
  let c : ℝ := 2+2/(m:ℝ)
  let t := ⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊
  have hfeas := (leastCore_spec (annihilator C) L hL).2.1
  obtain ⟨T,hT,hRisk⟩ := variable_quadratic_prefix_error C a m hm hdeg hb hlaw tau htau S
  refine ⟨T,?_,hRisk⟩
  intro x
  obtain ⟨A,hSA,hq,hcost⟩ := (hT x).1
  obtain ⟨B,hdis,hcard,hcharge⟩ := prefix_charge_residual (annihilator C) S A hSA c t hcost
  have hc : 0 ≤ c := (quadratic_mode_charge m hm).1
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

theorem variable_quadratic_profile_error
    (C : Submodule K (Word ι)) (a : Coeff ι) (m : ℕ) (hm : 2 ≤ m)
    (hdeg : degreeLE a 2) (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (hlaw : InfluenceLaw ι 2 (4/105.42) 2) (tau : ℝ) (htau : 0 < tau) (q : ℕ)
    (hprofile : let c : ℝ := 2+2/(m:ℝ)
      let t := ⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊
      ∀ j ≤ dualRank (annihilator C) univ, (generalizedWeight (annihilator C) j:ℝ) ≤ (t:ℝ)+c*j →
        min (Fintype.card ι) ⌊(t:ℝ)+c*j⌋₊ ≤ q) :
    ∃ T : QueryTree ι,(∀ x,T.queries x ≤ q ∧ T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ,(∀ x,0 ≤ p x) → (∑ x,p x)=1 → invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  let c : ℝ := 2+2/(m:ℝ)
  let t := ⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊
  obtain ⟨T,hT,hRisk⟩ := variable_quadratic_prefix_error C a m hm hdeg hb hlaw tau htau ∅
  have hc : 0 ≤ c := (quadratic_mode_charge m hm).1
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
#print axioms quadratic_reciprocal_row
#print axioms gram_reciprocal_weighted
#print axioms variable_quadratic_prefix_error
#print axioms variable_quadratic_density_error
#print axioms quadratic_mode_covers_half
#print axioms variable_quadratic_localized_error
#print axioms variable_quadratic_profile_error
#print axioms variable_quadratic_hybrid_error
end Nightfall.AdaptiveSpectralRestoration
