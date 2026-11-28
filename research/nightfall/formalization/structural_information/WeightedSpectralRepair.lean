import AdaptiveSpectralRestorationRepair

/-! Precise rank-paid mixed-fiber repair and terminating weighted closure.
The parent rank-injection proof is reused with exact union-size accounting.
Pinned parent source: 42258a0f49ac5c1dda1b500f3d7695510c32debf. -/
set_option maxHeartbeats 5000000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem disjoint_fiber_repair_precise {κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : Submodule K (Word ι)) (A S0 : Finset ι) (S : κ → Finset ι)
    (hne : ∀ j, (S j).Nonempty)
    (hread : ∀ j, Disjoint A (S j))
    (hbase : ∀ j, Disjoint S0 (S j))
    (hpair : ∀ j k, j ≠ k → Disjoint (S j) (S k))
    (hrel : ∀ j, indicator (S j) - indicator S0 ∈ residual D A) :
    ∃ B : Finset ι, A ⊆ B ∧
      B.card ≤ A.card + S0.card + ∑ j, (S j).card ∧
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

/-- The exceptional mixed triple. For d=2 this also removes mixed
triples that are already at the cap, preserving the budget. -/
def BadMixedTriple (D : Submodule K (Word ι)) (A : Finset ι) (d : ℕ) : Prop :=
  ∃ (S0 : Finset ι) (S : Fin 2 → Finset ι),
    S0.card=d-1 ∧ (∀ j,(S j).card=d) ∧
    (∀ j,Disjoint A (S j)) ∧ Function.Injective S ∧
    (∀ j,indicator (S j)-indicator S0 ∈ residual D A)

/-- Every exceptional mixed triple pays exactly its actual support cost
using the parent module's concrete rank-gain injection. -/
theorem mixed_triple_repair (D : Submodule K (Word ι)) (A : Finset ι)
    (d : ℕ) (hd : 2 ≤ d) (c : ℝ) (hc : 0 ≤ c)
    (hcharge : ((3*d-1:ℕ):ℝ) ≤ 2*c)
    (hshort : ∀ w ∈ residual D A, w ≠ 0 → 2*d-2 < (support w).card)
    (hbad : BadMixedTriple D A d) :
    ∃ B : Finset ι, A ⊆ B ∧ A ≠ B ∧
      (B.card:ℝ)-A.card ≤ c*((dualRank D B:ℝ)-dualRank D A) := by
  classical
  obtain ⟨S0,S,h0,hs,hread,hinj,hrel⟩ := hbad
  have h0le : S0.card ≤ d := by omega
  have hsle (j : Fin 2) : (S j).card ≤ d := by rw [hs j]
  have hne (j : Fin 2) : S j ≠ S0 := by
    intro he
    have hh := congrArg Finset.card he
    rw [hs j,h0] at hh
    omega
  have hbase (j : Fin 2) : Disjoint S0 (S j) :=
    (fiber_disjoint D A d hshort (S j) S0 (hsle j) h0le (hne j) (hrel j)).symm
  have hpair (j k : Fin 2) (hjk : j ≠ k) : Disjoint (S j) (S k) := by
    apply fiber_disjoint D A d hshort _ _ (hsle j) (hsle k) (fun h => hjk (hinj h))
    have hh := (residual D A).sub_mem (hrel j) (hrel k)
    convert hh using 1
    abel
  have hnon (j : Fin 2) : (S j).Nonempty := Finset.card_pos.mp (by rw [hs j]; omega)
  obtain ⟨B,hAB,hcard,hr⟩ := disjoint_fiber_repair_precise D A S0 S hnon hread hbase hpair hrel
  have hsum : (∑ j : Fin 2,(S j).card)=2*d := by simp [hs,two_mul]
  rw [h0,hsum] at hcard
  have hr' : dualRank D A+2 ≤ dualRank D B := by simpa using hr
  have hreal : (2:ℝ) ≤ (dualRank D B:ℝ)-dualRank D A := by
    have h : (dualRank D A:ℝ)+2 ≤ dualRank D B := by exact_mod_cast hr'
    linarith
  have hcard' : B.card ≤ A.card+(3*d-1) := by omega
  have hreal' : (B.card:ℝ)-A.card ≤ ((3*d-1:ℕ):ℝ) := by
    have h : (B.card:ℝ) ≤ (A.card:ℝ)+((3*d-1:ℕ):ℝ) := by exact_mod_cast hcard'
    linarith
  refine ⟨B,hAB,?_,hreal'.trans (hcharge.trans ?_)⟩
  · intro he; subst B; omega
  · simpa [mul_comm] using mul_le_mul_of_nonneg_left hreal hc

def WeightedClean (D : Submodule K (Word ι)) (A : Finset ι) (d m : ℕ) : Prop :=
  Clean D A d m ∧ ¬ BadMixedTriple D A d

theorem weighted_repair_exists (D : Submodule K (Word ι)) (A : Finset ι) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2:ℕ) ≤ c) (hc2 : (d*(m+1):ℕ) ≤ c*(m:ℝ))
    (hc3 : ((3*d-1:ℕ):ℝ) ≤ 2*c)
    (hdirty : ¬ WeightedClean D A d m) :
    ∃ B : Finset ι,A ⊆ B ∧ A ≠ B ∧
      (B.card:ℝ)-A.card ≤ c*((dualRank D B:ℝ)-dualRank D A) := by
  classical
  by_cases hclean : Clean D A d m
  · have hbad : BadMixedTriple D A d := by
      by_contra hn
      exact hdirty ⟨hclean,hn⟩
    have hc : 0 ≤ c := le_trans (by positivity : (0:ℝ) ≤ ((2*d-2:ℕ):ℝ)) hc1
    exact mixed_triple_repair D A d hd c hc hc3 hclean.1 hbad
  · exact repair_exists D A d m hd hm c hc1 hc2 hclean

theorem weighted_clean_closure (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2:ℕ) ≤ c) (hc2 : (d*(m+1):ℕ) ≤ c*(m:ℝ))
    (hc3 : ((3*d-1:ℕ):ℝ) ≤ 2*c) (A : Finset ι) :
    ∃ B : Finset ι,A ⊆ B ∧ WeightedClean D B d m ∧
      (B.card:ℝ)-A.card ≤ c*((dualRank D B:ℝ)-dualRank D A) := by
  classical
  let n := Fintype.card ι
  have aux : ∀ k : ℕ, ∀ A : Finset ι,n-A.card=k →
      ∃ B : Finset ι,A ⊆ B ∧ WeightedClean D B d m ∧
      (B.card:ℝ)-A.card ≤ c*((dualRank D B:ℝ)-dualRank D A) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hk
      by_cases hclean : WeightedClean D A d m
      · exact ⟨A,Finset.Subset.rfl,hclean,by simp⟩
      · obtain ⟨B,hAB,hne,hcost⟩ := weighted_repair_exists D A d m hd hm c hc1 hc2 hc3 hclean
        have hlt : A.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAB,hne⟩)
        have hBn : B.card ≤ n := Finset.card_le_univ B
        have hsmall : n-B.card < k := by omega
        obtain ⟨E,hBE,hE,hcostE⟩ := ih (n-B.card) hsmall B rfl
        exact ⟨E,hAB.trans hBE,hE,by linarith⟩
  exact aux (n-A.card) A rfl

theorem weighted_clean_empty (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c rho : ℝ)
    (hc1 : (2*d-2:ℕ) ≤ c) (hc2 : (d*(m+1):ℕ) ≤ c*(m:ℝ))
    (hc3 : ((3*d-1:ℕ):ℝ) ≤ 2*c)
    (hslack : c*rho < 1)
    (hdensity : ∀ A : Finset ι,(dualRank D A:ℝ) ≤ rho*A.card) :
    WeightedClean D ∅ d m := by
  classical
  by_contra h
  obtain ⟨B,_,hne,hcost⟩ := weighted_repair_exists D ∅ d m hd hm c hc1 hc2 hc3 h
  have hc : 0 ≤ c := le_trans (by positivity : (0:ℝ) ≤ ((2*d-2:ℕ):ℝ)) hc1
  have hb : (0:ℝ) < B.card := by
    exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Ne.symm hne)))
  simp [dualRank_empty] at hcost
  have hbnd := mul_le_mul_of_nonneg_left (hdensity B) hc
  have hstrict := mul_lt_mul_of_pos_right hslack hb
  nlinarith

#print axioms disjoint_fiber_repair_precise
#print axioms mixed_triple_repair
#print axioms weighted_repair_exists
#print axioms weighted_clean_closure
#print axioms weighted_clean_empty
end Nightfall.AdaptiveSpectralRestoration
