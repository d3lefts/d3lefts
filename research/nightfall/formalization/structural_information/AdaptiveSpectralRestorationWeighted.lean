import AdaptiveSpectralRestorationSimulation

/-! Weighted spectral restoration. Use maximal rank-paid closure; a weighted
row-sum bound replaces the ordinary uniform fiber-card bound. No changes to
the baseline modules, compiler or influence hypothesis. -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def PaidClosed (D : Submodule K (Word ι)) (A : Finset ι) (c : ℝ) : Prop :=
  ¬ ∃ B : Finset ι, A ⊆ B ∧ A ≠ B ∧
    (B.card : ℝ)-A.card ≤ c*((dualRank D B : ℝ)-dualRank D A)

theorem paidClosed_clean (D : Submodule K (Word ι)) (A : Finset ι) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c) (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (h : PaidClosed D A c) : Clean D A d m := by
  by_contra hn
  exact h (repair_exists D A d m hd hm c hc1 hc2 hn)

theorem disjoint_fiber_repair_exact {κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : Submodule K (Word ι)) (A S0 : Finset ι) (S : κ → Finset ι) (d : ℕ)
    (h0 : S0.card ≤ d)
    (hs : ∀ j, (S j).card ≤ d)
    (hne : ∀ j, (S j).Nonempty)
    (hread : ∀ j, Disjoint A (S j))
    (hbase : ∀ j, Disjoint S0 (S j))
    (hpair : ∀ j k, j ≠ k → Disjoint (S j) (S k))
    (hrel : ∀ j, indicator (S j) - indicator S0 ∈ residual D A) :
    ∃ B : Finset ι, A ⊆ B ∧
      B.card ≤ A.card + (S0.card + ∑ j : κ, (S j).card) ∧
      dualRank D A + Fintype.card κ ≤ dualRank D B := by
  classical
  let U : Finset ι := univ.biUnion S
  let B := A ∪ (S0 ∪ U)
  have hAB : A ⊆ B := Finset.subset_union_left
  have hS0 : S0 ⊆ B := Finset.subset_union_left.trans Finset.subset_union_right
  have hSj (j : κ) : S j ⊆ B := by
    intro i hi
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
  have hsup (j : κ) : support (indicator (S j)-indicator S0) ⊆ B := by
    intro i hi
    have hn := (mem_support _ _).1 hi
    by_cases h1 : i ∈ S j
    · exact hSj j h1
    · by_cases h2 : i ∈ S0
      · exact hS0 h2
      · exfalso; apply hn; simp [indicator,h1,h2]
  choose v hv he using fun j => lift_residual hAB (hrel j) (hsup j)
  choose p hp using hne
  have hpa (j : κ) : p j ∉ A := fun h => Finset.disjoint_left.mp (hread j) h (hp j)
  have hpriv (j k : κ) : v j (p k) = if j=k then 1 else 0 := by
    have h := congrFun (he j) (p k)
    rw [eraseRead_apply,if_neg (hpa k)] at h
    rw [h]
    have hnot : p k ∉ S0 := fun hm => Finset.disjoint_left.mp (hbase k) hm (hp k)
    by_cases hjk : j=k
    · subst j; simp [indicator,hp,hnot]
    · have hnotj : p k ∉ S j := fun hm => Finset.disjoint_left.mp (hpair j k hjk) hm (hp k)
      simp [indicator,hnot,hnotj,hjk]
  have hr := rank_gain D A B hAB v hv p hpa hpriv
  have hU : U.card ≤ ∑ j : κ, (S j).card := Finset.card_biUnion_le
  have hcard := Finset.card_union_le A (S0 ∪ U)
  have hcard2 := Finset.card_union_le S0 U
  refine ⟨B,hAB,?_,hr⟩
  change (A ∪ (S0 ∪ U)).card ≤ _
  omega


theorem paid_closure (D : Submodule K (Word ι)) (c : ℝ) (A : Finset ι) :
    ∃ B : Finset ι, A ⊆ B ∧ PaidClosed D B c ∧
      (B.card : ℝ)-A.card ≤ c*((dualRank D B : ℝ)-dualRank D A) := by
  classical
  let n := Fintype.card ι
  have aux : ∀ k : ℕ, ∀ A : Finset ι, n-A.card = k →
      ∃ B : Finset ι, A ⊆ B ∧ PaidClosed D B c ∧
        (B.card : ℝ)-A.card ≤ c*((dualRank D B : ℝ)-dualRank D A) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hk
      by_cases hclean : PaidClosed D A c
      · exact ⟨A,Finset.Subset.rfl,hclean,by simp⟩
      · have he : ∃ B : Finset ι, A ⊆ B ∧ A ≠ B ∧
            (B.card : ℝ)-A.card ≤ c*((dualRank D B : ℝ)-dualRank D A) := by
          by_contra hn
          exact hclean hn
        obtain ⟨B,hAB,hne,hcost⟩ := he
        have hlt : A.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAB,hne⟩)
        have hBn : B.card ≤ n := Finset.card_le_univ B
        have hsmall : n-B.card < k := by omega
        obtain ⟨E,hBE,hE,hcostE⟩ := ih (n-B.card) hsmall B rfl
        exact ⟨E,hAB.trans hBE,hE,by linarith⟩
  exact aux (n-A.card) A rfl

theorem paid_empty (D : Submodule K (Word ι)) (c rho : ℝ)
    (hc : 0 ≤ c) (hslack : c*rho < 1)
    (hdensity : ∀ A : Finset ι, (dualRank D A:ℝ) ≤ rho*A.card) :
    PaidClosed D ∅ c := by
  rintro ⟨B,_,hne,hcost⟩
  have hb : (0:ℝ) < B.card := by
    exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Ne.symm hne)))
  simp [dualRank_empty] at hcost
  have hbnd := mul_le_mul_of_nonneg_left (hdensity B) hc
  have hstrict := mul_lt_mul_of_pos_right hslack hb
  nlinarith

def riskFactor (d : ℕ) : ℕ := if d=2 then 2 else 1

/-- Allowed parameter choices preserve the baseline density thresholds. -/
def WeightedMode (d m : ℕ) (c : ℝ) : Prop :=
  (d=2 ∧ m=4 ∧ c=5/2) ∨ (3≤d ∧ m=3 ∧ c=(2*d-2:ℕ))

theorem pair_card_lower (D : Submodule K (Word ι)) (A : Finset ι) (d : ℕ)
    (hshort : ∀ w ∈ residual D A, w ≠ 0 → 2*d-2 < (support w).card)
    (S T : Finset ι) (hne : S ≠ T)
    (hrel : indicator T-indicator S ∈ residual D A) :
    2*d-2 < S.card+T.card := by
  have hn : indicator T-indicator S ≠ 0 :=
    fun h => hne (indicator_injective (sub_eq_zero.mp h)).symm
  have hs : support (indicator T-indicator S) ⊆ S ∪ T := by
    intro i hi
    by_contra h
    have hS : i ∉ S := fun hh => h (Finset.mem_union_left _ hh)
    have hT : i ∉ T := fun hh => h (Finset.mem_union_right _ hh)
    exact (mem_support _ _).1 hi (by simp [indicator,hS,hT])
  exact (hshort _ hrel hn).trans_le ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))

theorem paid_no_triple (D : Submodule K (Word ι)) (A : Finset ι) (d : ℕ)
    (c : ℝ) (hc : 0 ≤ c) (hp : PaidClosed D A c)
    (hshort : ∀ w ∈ residual D A, w ≠ 0 → 2*d-2 < (support w).card)
    (F : Finset (Finset ι))
    (hF : ∀ S ∈ F, S.card ≤ d ∧ Disjoint A S ∧ S.Nonempty)
    (S0 : Finset ι) (h0 : S0 ∈ F)
    (hcost : (S0.card:ℝ)+2*(d:ℝ) ≤ c*2) :
    (F.filter (fun S => indicator S-indicator S0 ∈ residual D A)).card ≤ 2 := by
  classical
  let G := F.filter (fun S => indicator S-indicator S0 ∈ residual D A)
  have hG0 : S0 ∈ G := by simp [G,h0]
  by_contra hn
  have hm : 2 ≤ (G.erase S0).card := by
    rw [Finset.card_erase_of_mem hG0]
    change ¬ G.card ≤ 2 at hn
    omega
  obtain ⟨H,hH,hcard⟩ := Finset.exists_subset_card_eq hm
  let e := Finset.equivFinOfCardEq hcard
  let S : Fin 2 → Finset ι := fun j => (e.symm j).1
  have hmem (j : Fin 2) : S j ∈ G.erase S0 := hH (e.symm j).2
  have hh (j : Fin 2) : S j ∈ F ∧ indicator (S j)-indicator S0 ∈ residual D A :=
    Finset.mem_filter.mp (Finset.mem_of_mem_erase (hmem j))
  have hinj : Function.Injective S := by
    intro j k h
    exact e.symm.injective (Subtype.ext h)
  have hbase (j : Fin 2) : Disjoint S0 (S j) :=
    (fiber_disjoint D A d hshort (S j) S0 (hF _ (hh j).1).1 (hF _ h0).1
      (Finset.ne_of_mem_erase (hmem j)) (hh j).2).symm
  have hpair (j k : Fin 2) (hjk : j ≠ k) : Disjoint (S j) (S k) := by
    apply fiber_disjoint D A d hshort (S j) (S k) (hF _ (hh j).1).1
      (hF _ (hh k).1).1 (fun h => hjk (hinj h))
    have he := (residual D A).sub_mem (hh j).2 (hh k).2
    have heq : indicator (S j)-indicator S0-(indicator (S k)-indicator S0) =
        indicator (S j)-indicator (S k) := by abel
    rwa [heq] at he
  obtain ⟨B,hAB,hB,hr⟩ := disjoint_fiber_repair_exact D A S0 S d (hF _ h0).1
    (fun j => (hF _ (hh j).1).1) (fun j => (hF _ (hh j).1).2.2)
    (fun j => (hF _ (hh j).1).2.1) hbase hpair (fun j => (hh j).2)
  have hr' : dualRank D A + 2 ≤ dualRank D B := by simpa using hr
  have hsum : (∑ j : Fin 2, (S j).card) ≤ 2*d := by
    calc
      _ ≤ ∑ _j : Fin 2,d := Finset.sum_le_sum fun j _ => (hF _ (hh j).1).1
      _ = _ := by simp
  have hB' : B.card ≤ A.card + (S0.card + 2*d) := by omega
  have hbR : (B.card:ℝ) ≤ (A.card:ℝ)+((S0.card:ℝ)+2*(d:ℝ)) := by exact_mod_cast hB'
  have hrR : (dualRank D A:ℝ)+2 ≤ dualRank D B := by exact_mod_cast hr'
  have hpaid := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ (dualRank D B:ℝ)-dualRank D A by linarith) hc
  apply hp
  refine ⟨B,hAB,?_,by linarith⟩
  intro h
  subst B
  omega

theorem weighted_clean_row (D : Submodule K (Word ι)) (A : Finset ι) (d m : ℕ)
    (c : ℝ) (hmode : WeightedMode d m c) (hc : 0 ≤ c)
    (hclean : Clean D A d m) (hpaid : PaidClosed D A c)
    (F : Finset (Finset ι)) (hF : ∀ S ∈ F,S.card ≤ d ∧ Disjoint A S ∧ S.Nonempty)
    (S0 : Finset ι) (h0 : S0 ∈ F) :
    (F.filter (fun S => indicator S-indicator S0 ∈ residual D A)).card
      ≤ riskFactor d * S0.card := by
  classical
  let G := F.filter (fun S => indicator S-indicator S0 ∈ residual D A)
  have hG0 : S0 ∈ G := by simp [G,h0]
  have hcard : G.card ≤ m := clean_fiber_card D A d m hclean F
    (fun S hS => ⟨(hF S hS).1,(hF S hS).2.1⟩) S0 h0
  have hpos := Finset.card_pos.mpr (hF S0 h0).2.2
  change G.card ≤ riskFactor d * S0.card
  by_cases hsingle : G.card ≤ 1
  · have hk : 1 ≤ riskFactor d := by unfold riskFactor; split_ifs <;> omega
    exact hsingle.trans (Nat.succ_le_of_lt (Nat.mul_pos (by omega) hpos))
  have hne : (G.erase S0).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hG0]
    omega
  obtain ⟨T,hT⟩ := hne
  have hTG : T ∈ G := Finset.mem_of_mem_erase hT
  have ht : T ∈ F ∧ indicator T-indicator S0 ∈ residual D A := Finset.mem_filter.mp hTG
  have hpair := pair_card_lower D A d hclean.1 S0 T
    (Ne.symm (Finset.ne_of_mem_erase hT)) ht.2
  have htdeg := (hF T ht.1).1
  have hbase : d-1 ≤ S0.card := by omega
  rcases hmode with ⟨hd,hm,he⟩ | ⟨hd,hm,he⟩
  · have hk : riskFactor d=2 := by simp [riskFactor,hd]
    rw [hk]
    by_cases hb : 2 ≤ S0.card
    · omega
    have hsmall : S0.card = 1 := by omega
    have hcost : (S0.card:ℝ)+2*(d:ℝ) ≤ c*2 := by rw [hsmall,hd,he]; norm_num
    have htwo := paid_no_triple D A d c hc hpaid hclean.1 F hF S0 h0 hcost
    change G.card ≤ 2 at htwo
    omega
  · have hk : riskFactor d=1 := by unfold riskFactor; split_ifs <;> omega
    rw [hk,one_mul]
    by_cases hb : 3 ≤ S0.card
    · omega
    have hsmall : S0.card=2 ∧ d=3 := by omega
    have hcost : (S0.card:ℝ)+2*(d:ℝ) ≤ c*2 := by rw [he,hsmall.1,hsmall.2]; norm_num
    have htwo := paid_no_triple D A d c hc hpaid hclean.1 F hF S0 h0 hcost
    change G.card ≤ 2 at htwo
    omega

theorem gram_row_weighted {J : Type*} [DecidableEq J]
    (F : Finset J) (R : J → J → Prop) [DecidableRel R]
    (a : J → ℝ) (G : J → J → ℝ) (mass : ℝ) (m : ℕ) (w : J → ℕ)
    (hmass : 0 ≤ mass)
    (hsym : ∀ i j, R i j ↔ R j i)
    (hcard : ∀ i ∈ F, (F.filter (R i)).card ≤ m*w i)
    (habs : ∀ i ∈ F, ∀ j ∈ F, |G i j| ≤ mass)
    (hzero : ∀ i ∈ F, ∀ j ∈ F, ¬ R i j → G i j=0) :
    (∑ i ∈ F, ∑ j ∈ F,a i*a j*G i j) ≤ mass*(m:ℝ)*(∑ i ∈ F,(w i:ℝ)*(a i)^2) := by
  classical
  have hterm (i j : J) (hi : i ∈ F) (hj : j ∈ F) :
      a i*a j*G i j ≤ if R i j then mass*((a i)^2+(a j)^2)/2 else 0 := by
    by_cases h : R i j
    · rw [if_pos h]
      have h1 : |a i| * |a j| ≤ ((a i)^2+(a j)^2)/2 := by
        nlinarith [sq_nonneg (|a i|-|a j|),sq_abs (a i),sq_abs (a j)]
      calc
        _ ≤ |a i*a j*G i j| := le_abs_self _
        _ = |a i| * |a j| * |G i j| := by rw [abs_mul,abs_mul]
        _ ≤ |a i| * |a j| * mass := mul_le_mul_of_nonneg_left (habs i hi j hj) (by positivity)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h1 hmass]
    · rw [if_neg h,hzero i hi j hj h,mul_zero]
  have hsum := Finset.sum_le_sum (fun i hi =>
    Finset.sum_le_sum (fun j hj => hterm i j hi hj))
  have hrow (i : J) (hi : i ∈ F) :
      (∑ j ∈ F,if R i j then (a i)^2 else 0) ≤ (m:ℝ)*((w i:ℝ)*(a i)^2) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    have hh : ((F.filter (R i)).card:ℝ) ≤ (m:ℝ)*(w i:ℝ) := by exact_mod_cast hcard i hi
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh (sq_nonneg (a i))
  have hA : (∑ i ∈ F,∑ j ∈ F,if R i j then (a i)^2 else 0)
      ≤ (m:ℝ)*(∑ i ∈ F,(w i:ℝ)*(a i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hrow
  have hB : (∑ i ∈ F,∑ j ∈ F,if R i j then (a j)^2 else 0) =
      ∑ i ∈ F,∑ j ∈ F,if R i j then (a i)^2 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : R i j
    · simp [h,(hsym i j).mp h]
    · have hn : ¬ R j i := fun he => h ((hsym j i).mp he)
      simp [h,hn]
  have heq : (∑ i ∈ F,∑ j ∈ F,if R i j then mass*((a i)^2+(a j)^2)/2 else 0) =
      mass/2*((∑ i ∈ F,∑ j ∈ F,if R i j then (a i)^2 else 0)+
        (∑ i ∈ F,∑ j ∈ F,if R i j then (a j)^2 else 0)) := by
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

theorem cylinder_weighted_spectral_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (A : Finset ι) (h : Word ι) (d m : ℕ) (c : ℝ) (hmode : WeightedMode d m c) (hc0 : 0 ≤ c)
    (hc : Clean D A d m) (hpaid : PaidClosed D A c)
    (F : Finset (Finset ι)) (hF : ∀ S ∈ F, S.card ≤ d ∧ Disjoint A S ∧ S.Nonempty)
    (a : Finset ι → ℝ) :
    (∑ x, cylinderMass p A h x*(∑ S ∈ F,a S*character (indicator S) x)^2)
      ≤ (∑ x,cylinderMass p A h x)*(riskFactor d:ℝ)*(∑ S ∈ F,(S.card:ℝ)*(a S)^2) := by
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
  have hcard : ∀ S ∈ F,(F.filter (R S)).card ≤ riskFactor d * S.card :=
    fun S hS => weighted_clean_row D A d m c hmode hc0 hc hpaid F hF S hS
  have hzero (S : Finset ι) (hS : S ∈ F) (T : Finset ι) (hT : T ∈ F) (hn : ¬R S T) :
      G S T = 0 := by
    exact cylinder_gram_zero D p hp A h S T (hF S hS).2.1 (hF T hT).2.1
      (fun he => hn ((hsym T S).mp he))
  have hb := gram_row_weighted F R a G (∑ x,p' x) (riskFactor d) (fun S => S.card)
    (Finset.sum_nonneg fun x _ => hp' x) hsym hcard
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


theorem cylinder_weighted_coeff_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (A : Finset ι) (h : Word ι) (d m : ℕ) (c : ℝ)
    (hmode : WeightedMode d m c) (hc0 : 0 ≤ c) (hc : Clean D A d m)
    (hpaid : PaidClosed D A c) (a : Coeff ι) (hd : degreeLE a d) (hu : unreadCoeffs a A) :
    (∑ x,cylinderMass p A h x*(poly a x-a ∅)^2)
      ≤ (∑ x,cylinderMass p A h x)*(riskFactor d:ℝ)*(∑ i,influence a i) := by
  classical
  let F : Finset (Finset ι) := univ.erase ∅
  have hf : ∀ S ∈ active a F, S.card ≤ d ∧ Disjoint A S ∧ S.Nonempty := by
    intro S hS
    have hh := active_support a A d hd hu F S hS
    have hm := active_subset a F hS
    exact ⟨hh.1,hh.2,Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hm)⟩
  have hb := cylinder_weighted_spectral_loss D p hp0 hp A h d m c hmode hc0 hc hpaid
    (active a F) hf a
  simp only [active_sum] at hb
  rw [total_influence]
  have hsum : (∑ S ∈ active a F,(S.card:ℝ)*(a S)^2) ≤
      ∑ S : Finset ι,(S.card:ℝ)*(a S)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg ((active_subset a F).trans (Finset.subset_univ F))
      (fun S _ _ => by positivity)
  have hmass : 0 ≤ ∑ x,cylinderMass p A h x := by
    apply Finset.sum_nonneg
    intro x _
    unfold cylinderMass
    split_ifs <;> simp [hp0 x]
  simpa only [poly_centered, F] using
    hb.trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg hmass (by positivity)))

noncomputable def weightedCloseSet (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ)) (A : Finset ι) : Finset ι :=
  Classical.choose (paid_closure D c A)

theorem weightedCloseSet_spec (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ)) (A : Finset ι) :
    let B := weightedCloseSet D d m hd hm c hc1 hc2 A
    A ⊆ B ∧ PaidClosed D B c ∧
      (B.card:ℝ)-A.card ≤ c*((dualRank D B:ℝ)-dualRank D A) :=
  Classical.choose_spec (paid_closure D c A)

noncomputable def weightedNextRead (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (chooseCoord : History ι → Option ι) (h : History ι) : Finset ι :=
  match chooseCoord h with
  | none => h.1
  | some i => weightedCloseSet D d m hd hm c hc1 hc2 (insert i h.1)

theorem weightedNextRead_spec (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (chooseCoord : History ι → Option ι) (h : History ι)
    (hclean : PaidClosed D h.1 c) :
    let B := weightedNextRead D d m hd hm c hc1 hc2 chooseCoord h
    h.1 ⊆ B ∧ PaidClosed D B c ∧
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
    obtain ⟨hs,hcB,hcost⟩ := weightedCloseSet_spec D d m hd hm c hc1 hc2 A'
    simp only [weightedNextRead,he]
    refine ⟨hsub.trans hs,hcB,?_⟩
    linarith [mul_le_mul_of_nonneg_left hr' hc]

theorem weighted_schedule_rank_budget (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c rho : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hslack : c*rho < 1)
    (hdensity : ∀ A : Finset ι, (dualRank D A:ℝ) ≤ rho*A.card)
    (chooseCoord : History ι → Option ι) (x : Word ι) (t : ℕ) :
    let next := weightedNextRead D d m hd hm c hc1 hc2 chooseCoord
    let A := (runSchedule next x t).1
    PaidClosed D A c ∧ (A.card:ℝ) ≤ (t:ℝ)/(1-c*rho) := by
  classical
  let next := weightedNextRead D d m hd hm c hc1 hc2 chooseCoord
  have hc : 0 ≤ c := le_trans (by positivity : (0:ℝ) ≤ ((2*d-2:ℕ):ℝ)) hc1
  have h : ∀ t, PaidClosed D (runSchedule next x t).1 c ∧
      ((runSchedule next x t).1.card:ℝ) ≤ (t:ℝ)+c*dualRank D (runSchedule next x t).1 := by
    intro t
    induction t with
    | zero =>
      simp only [runSchedule]
      refine ⟨paid_empty D c rho hc hslack hdensity,?_⟩
      simp [dualRank_empty]
    | succ t ih =>
      have hs := weightedNextRead_spec D d m hd hm c hc1 hc2 chooseCoord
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
    (chooseCoord : History ι → Option ι) (h : History ι) :
    h.1 ⊆ weightedNextRead D d m hd hm c hc1 hc2 chooseCoord h := by
  cases he : chooseCoord h with
  | none => simp [weightedNextRead,he]
  | some i =>
    simp only [weightedNextRead,he]
    exact (Finset.subset_insert _ _).trans
      (weightedCloseSet_spec D d m hd hm c hc1 hc2 (insert i h.1)).1

theorem cylinder_weighted_raw_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x,0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (a : Coeff ι) (d m : ℕ) (c : ℝ) (hmode : WeightedMode d m c) (hc0 : 0 ≤ c) (hd : degreeLE a d) (h : History ι)
    (hc : Clean D h.1 d m) (hpaid : PaidClosed D h.1 c) :
    (∑ x,cylinderMass p h.1 h.2 x*(poly a x-historyOutput a h)^2)
      ≤ (∑ x,cylinderMass p h.1 h.2 x)*(riskFactor d:ℝ)*historyPhi a h := by
  classical
  have hl := cylinder_weighted_coeff_loss D p hp0 hp h.1 h.2 d m c hmode hc0 hc hpaid
    (historyCoeff a h) (restrict_degree a h.1 h.2 d hd) (restrict_unread a h.1 h.2)
  have he : (∑ x,cylinderMass p h.1 h.2 x*(poly a x-historyOutput a h)^2) =
      ∑ x,cylinderMass p h.1 h.2 x*(poly (historyCoeff a h) x-historyCoeff a h ∅)^2 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hh : ∀ j ∈ h.1,x j=h.2 j
    · simp only [historyOutput,historyCoeff,restrict_poly,fixRead_of_match _ _ _ hh]
    · simp [cylinderMass,hh]
  rw [he]
  exact hl

theorem adaptive_spectral_restoration_weighted
    (C : Submodule K (Word ι)) (a : Coeff ι) (d m t : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hdeg : degreeLE a d)
    (hbounded : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c rho : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha)
    (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2 : ℕ) ≤ c) (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hmode : WeightedMode d m c) (hslack : c*rho < 1)
    (hdensity : ∀ A : Finset ι, (dualRank (annihilator C) A:ℝ) ≤ rho*A.card) :
    ∃ T : QueryTree ι,
      (∀ x,(T.queries x:ℝ) ≤ (t:ℝ)/(1-c*rho) ∧
        T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ, (∀ x,0 ≤ p x) → (∑ x,p x)=1 →
        invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤
        (riskFactor d:ℝ)*(((d:ℝ)/4)^(-(alpha-1))+
          (alpha-1)*(a0/(d:ℝ)^alpha)*(t:ℝ))^(-1/(alpha-1)) := by
  classical
  let D := annihilator C
  let k := a0/(d:ℝ)^alpha
  let e := alpha-1
  let B := ((d:ℝ)/4)^(-e)
  let choose := choosePrimary a k alpha
  let next := weightedNextRead D d m hd hm c hc1 hc2 choose
  let output := historyOutput a
  let T := compileSchedule next output t (∅,0)
  have hd0 : 0 < d := by omega
  have hdreal : (0:ℝ) < d := by exact_mod_cast hd0
  have hk : 0 ≤ k := by
    dsimp [k]
    exact div_nonneg ha0.le (Real.rpow_nonneg hdreal.le _)
  have he : 0 < e := by dsimp [e]; linarith
  have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  have hnext : ∀ h,h.1 ⊆ next h := weightedNextRead_mono D d m hd hm c hc1 hc2 choose
  have hbudget (x : Word ι) (j : ℕ) :=
    weighted_schedule_rank_budget D d m hd hm c rho hc1 hc2 hslack hdensity choose x j
  have hc0 : 0 ≤ c := le_trans (by positivity : (0:ℝ) ≤ ((2*d-2:ℕ):ℝ)) hc1
  have hpaid (x : Word ι) (j : ℕ) : PaidClosed D (runSchedule next x j).1 c := (hbudget x j).1
  have hclean (x : Word ι) (j : ℕ) : Clean D (runSchedule next x j).1 d m :=
    paidClosed_clean D _ d m hd hm c hc1 hc2 (hpaid x j)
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
          rw [weightedNextRead,hs]
          exact (weightedCloseSet_spec D d m hd hm c hc1 hc2 (insert i h.1)).1 (Finset.mem_insert_self _ _)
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
      (fun h x => (poly a x-output h)^2) (fun h _ => (riskFactor d:ℝ)*historyPhi a h)
      (fun x => by
        have h := cylinder_weighted_raw_loss D p hp0 hp a d m c hmode hc0 hdeg _ (hclean x t) (hpaid x t)
        rw [← Finset.sum_mul]
        simpa [output,mul_assoc] using h)
    have hloss' : (∑ x,p x*(poly a x-T.eval x)^2) ≤ (riskFactor d:ℝ)*u t := by
      rw [huEq,Finset.mul_sum]
      convert hloss using 1
      · apply Finset.sum_congr rfl
        intro x _
        rw [(compiled_schedule_terminal next hnext output x t).1]
      · apply Finset.sum_congr rfl
        intro x _
        ring
    exact hloss'.trans (mul_le_mul_of_nonneg_left hrate (by positivity))

theorem adaptive_spectral_restoration_weighted_error
    (C : Submodule K (Word ι)) (a : Coeff ι) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hdeg : degreeLE a d)
    (hbounded : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c rho tau : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha)
    (htau : 0 < tau) (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2 : ℕ) ≤ c) (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hmode : WeightedMode d m c) (hslack : c*rho < 1)
    (hdensity : ∀ A : Finset ι, (dualRank (annihilator C) A:ℝ) ≤ rho*A.card) :
    let t := ⌈(((riskFactor d:ℝ)/tau)^(alpha-1)-((d:ℝ)/4)^(-(alpha-1)))/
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
  let z := (riskFactor d:ℝ)/tau
  let t := ⌈(z^e-B)/(e*k)⌉₊
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hm0 : 0 < (riskFactor d:ℝ) := by exact_mod_cast (show 0 < riskFactor d by unfold riskFactor; split_ifs <;> omega)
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
  have hinv : (z^e)^(-1/e) = tau/(riskFactor d:ℝ) := by
    rw [← Real.rpow_mul hz.le]
    have hh : e*(-1/e)=(-1:ℝ) := by field_simp
    rw [hh,Real.rpow_neg_one]
    dsimp [z]
    field_simp
  rw [hinv] at hpow
  have hrate : (riskFactor d:ℝ)*(B+e*k*(t:ℝ))^(-1/e) ≤ tau := by
    have hh := mul_le_mul_of_nonneg_left hpow hm0.le
    have heq : (riskFactor d:ℝ)*(tau/(riskFactor d:ℝ))=tau := by field_simp
    exact hh.trans_eq heq
  obtain ⟨T,hT,hRisk⟩ := adaptive_spectral_restoration_weighted C a d m t hd hm hdeg hbounded
    a0 alpha c rho ha0 halpha hlaw hc1 hc2 hmode hslack hdensity
  refine ⟨T,hT,?_⟩
  intro p hp0 hp1 hp
  exact (hRisk p hp0 hp1 hp).trans hrate


set_option pp.fullNames true

#print axioms disjoint_fiber_repair_exact
#print axioms paid_closure
#print axioms weighted_clean_row
#print axioms gram_row_weighted
#print axioms adaptive_spectral_restoration_weighted
#print axioms adaptive_spectral_restoration_weighted_error

end Nightfall.AdaptiveSpectralRestoration
