import AdaptiveSpectralRestorationV4Core

/-! v4.2 structural optimization: exact integer perturbations, the greatest
maximizer and actual one-batch paid closure. -/
set_option maxHeartbeats 12000000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem repair_strict_rank (D : Submodule K (Word ι)) (A B : Finset ι)
    (hAB : A ⊆ B) (hne : A ≠ B) (c : ℝ) (hc : 0 ≤ c)
    (hcost : (B.card:ℝ)-A.card ≤ c*((dualRank D B:ℝ)-dualRank D A)) :
    dualRank D A < dualRank D B := by
  have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAB,hne⟩)
  have hcard' : (A.card:ℝ)<B.card := by exact_mod_cast hcard
  by_contra hn
  have hr : (dualRank D B:ℝ) ≤ dualRank D A := by exact_mod_cast le_of_not_gt hn
  have hm := mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hr)
  linarith

/-- Integer primary scores dominate a signed cardinal tie-break. -/
theorem integer_perturbation (n : ℕ) (s t : ℤ) (a b : ℕ)
    (ha : a ≤ n) (hb : b ≤ n) (hst : s < t) :
    ((n:ℤ)+1)*s+(a:ℤ) < ((n:ℤ)+1)*t+(b:ℤ) ∧
    ((n:ℤ)+1)*s-(a:ℤ) < ((n:ℤ)+1)*t-(b:ℤ) := by
  have h : 1 ≤ t-s := by omega
  have hn : (0:ℤ) ≤ (n:ℤ)+1 := by positivity
  have hh := mul_le_mul_of_nonneg_left h hn
  have ha' : (a:ℤ) ≤ n := by exact_mod_cast ha
  have hb' : (b:ℤ) ≤ n := by exact_mod_cast hb
  have ha0 : (0:ℤ) ≤ a := by positivity
  have hb0 : (0:ℤ) ≤ b := by positivity
  constructor <;> nlinarith

noncomputable def integerScore (D : Submodule K (Word ι)) (p q : ℕ) (A : Finset ι) : ℤ :=
  (q:ℤ)*A.card-(p:ℤ)*dualRank D A

theorem score_surplus (D : Submodule K (Word ι)) (p q : ℕ) (hq : 0 < q) (A : Finset ι) :
    (integerScore D p q A:ℝ) = -(q:ℝ)*surplus D ((p:ℝ)/q) A := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  unfold integerScore surplus
  push_cast
  field_simp [hq'] <;> ring

theorem least_core_integer_minimizer (D : Submodule K (Word ι)) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q) (A : Finset ι)
    (hmin : ∀ B : Finset ι, ((Fintype.card ι:ℤ)+1)*integerScore D p q A+(A.card:ℤ) ≤
      ((Fintype.card ι:ℤ)+1)*integerScore D p q B+(B.card:ℤ)) :
    A = leastCore D ((p:ℝ)/q) (by positivity) := by
  let L : ℝ := (p:ℝ)/q
  have hL : 0 < L := by dsimp [L]; positivity
  let S := leastCore D L hL
  have hs := leastCore_spec D L hL
  have hA : CoreMax D L A := by
    intro B
    by_contra hn
    have hlt : surplus D L A < surplus D L B := lt_of_not_ge hn
    have hq' : (0:ℝ)<q := by exact_mod_cast hq
    have h := mul_lt_mul_of_pos_left hlt hq'
    have hscore : integerScore D p q B < integerScore D p q A := by
      have hb := score_surplus D p q hq B
      have ha := score_surplus D p q hq A
      change (integerScore D p q B:ℝ) = -(q:ℝ)*surplus D L B at hb
      change (integerScore D p q A:ℝ) = -(q:ℝ)*surplus D L A at ha
      exact_mod_cast (show (integerScore D p q B:ℝ)<(integerScore D p q A:ℝ) by linarith)
    exact (not_lt_of_ge (hmin B)) (integer_perturbation _ _ _ _ _ (Finset.card_le_univ B) (Finset.card_le_univ A) hscore).1
  have hSA : S ⊆ A := hs.2.2 A ((feasible_iff_no_increment D L hL A).2 (fun B _ => hA B))
  have he : surplus D L A = surplus D L S := le_antisymm (hs.1 A) (hA S)
  have hscores : integerScore D p q A = integerScore D p q S := by
    have ha := score_surplus D p q hq A
    have hb := score_surplus D p q hq S
    change (integerScore D p q A:ℝ) = -(q:ℝ)*surplus D L A at ha
    change (integerScore D p q S:ℝ) = -(q:ℝ)*surplus D L S at hb
    exact_mod_cast (show (integerScore D p q A:ℝ)=(integerScore D p q S:ℝ) by rw [ha,hb,he])
  have hc := hmin S
  rw [hscores] at hc
  have hc' : A.card ≤ S.card := by omega
  exact (Finset.eq_of_subset_of_card_le hSA hc').symm

/-- The greatest surplus maximizer over supersets of the current read set.
Equivalently maximize H(J) over unread J, with the constant H(empty)=0. -/
theorem greatest_paid_maximizer (D : Submodule K (Word ι)) (A : Finset ι)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ B : Finset ι, A ⊆ B ∧
      (∀ X : Finset ι,A ⊆ X → surplus D c X ≤ surplus D c B) ∧
      (∀ X : Finset ι,A ⊆ X → surplus D c X = surplus D c B → X ⊆ B) ∧
      PaidClosed D B c ∧
      (B.card:ℝ)-A.card ≤ c*((dualRank D B:ℝ)-dualRank D A) := by
  classical
  let F := (univ : Finset (Finset ι)).filter (fun X => A ⊆ X)
  have hF : F.Nonempty := ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl⟩⟩
  obtain ⟨M,hM,hm⟩ := Finset.exists_max_image F (surplus D c) hF
  let G := F.filter (fun X => surplus D c X=surplus D c M)
  have hG : G.Nonempty := ⟨M,Finset.mem_filter.mpr ⟨hM,rfl⟩⟩
  obtain ⟨B,hB,hb⟩ := Finset.exists_max_image G Finset.card hG
  have hAB : A ⊆ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
  have heB := (Finset.mem_filter.mp hB).2
  have hmax (X : Finset ι) (hAX : A ⊆ X) : surplus D c X ≤ surplus D c B := by
    rw [heB]
    exact hm X (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hAX⟩)
  have hgreat (X : Finset ι) (hAX : A ⊆ X) (hx : surplus D c X=surplus D c B) : X ⊆ B := by
    have hI : A ⊆ X∩B := fun i hi => Finset.mem_inter.mpr ⟨hAX hi,hAB hi⟩
    have hU : A ⊆ X∪B := hAX.trans Finset.subset_union_left
    have hsuper := surplus_supermodular D c hc X B
    have hu := hmax (X∪B) hU
    have hi := hmax (X∩B) hI
    have heU : surplus D c (X∪B)=surplus D c M := by linarith
    have hmem : X∪B∈G := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU⟩,heU⟩
    have hcard := hb (X∪B) hmem
    have he : B=X∪B := Finset.eq_of_subset_of_card_le Finset.subset_union_right hcard
    exact he.symm ▸ Finset.subset_union_left
  refine ⟨B,hAB,hmax,hgreat,?_,?_⟩
  · rintro ⟨X,hBX,hne,hcost⟩
    have hh := hmax X (hAB.trans hBX)
    have he : surplus D c X=surplus D c B := by unfold surplus at *; linarith
    exact hne (Finset.Subset.antisymm hBX (hgreat X (hAB.trans hBX) he))
  · have hh := hmax A Finset.Subset.rfl
    unfold surplus at hh
    linarith

theorem greatest_closure_integer_minimizer (D : Submodule K (Word ι))
    (A B : Finset ι) (p q : ℕ) (hp : 0<p) (hq : 0<q) (hAB : A ⊆ B)
    (hmin : ∀ X : Finset ι, A ⊆ X →
      ((Fintype.card ι:ℤ)+1)*integerScore D p q B-(B.card:ℤ) ≤
        ((Fintype.card ι:ℤ)+1)*integerScore D p q X-(X.card:ℤ)) :
    PaidClosed D B ((p:ℝ)/q) ∧
      (B.card:ℝ)-A.card ≤ ((p:ℝ)/q)*((dualRank D B:ℝ)-dualRank D A) := by
  let c : ℝ := (p:ℝ)/q
  have hc : 0≤c := by dsimp [c]; positivity
  obtain ⟨M,hAM,hmax,hgreat,hclosed,hpaid⟩ := greatest_paid_maximizer D A c hc
  have hBmax (X : Finset ι) (hAX : A⊆X) : surplus D c X ≤ surplus D c B := by
    by_contra hn
    have hlt : surplus D c B < surplus D c X := lt_of_not_ge hn
    have hq' : (0:ℝ)<q := by exact_mod_cast hq
    have h := mul_lt_mul_of_pos_left hlt hq'
    have hx := score_surplus D p q hq X
    have hb := score_surplus D p q hq B
    change (integerScore D p q X:ℝ) = -(q:ℝ)*surplus D c X at hx
    change (integerScore D p q B:ℝ) = -(q:ℝ)*surplus D c B at hb
    have hs : integerScore D p q X < integerScore D p q B := by
      exact_mod_cast (show (integerScore D p q X:ℝ)<(integerScore D p q B:ℝ) by linarith)
    exact (not_lt_of_ge (hmin X hAX)) (integer_perturbation _ _ _ _ _ (Finset.card_le_univ X) (Finset.card_le_univ B) hs).2
  have he := le_antisymm (hmax B hAB) (hBmax M hAM)
  have hBM := hgreat B hAB he
  have hscores : integerScore D p q B=integerScore D p q M := by
    have hb := score_surplus D p q hq B
    have hm := score_surplus D p q hq M
    change (integerScore D p q B:ℝ) = -(q:ℝ)*surplus D c B at hb
    change (integerScore D p q M:ℝ) = -(q:ℝ)*surplus D c M at hm
    exact_mod_cast (show (integerScore D p q B:ℝ)=(integerScore D p q M:ℝ) by rw [hb,hm,he])
  have hh := hmin M hAM
  rw [hscores] at hh
  have hcard : M.card≤B.card := by omega
  have heq := Finset.eq_of_subset_of_card_le hBM hcard
  subst B
  exact ⟨hclosed,hpaid⟩

set_option pp.fullNames true
#print axioms repair_strict_rank
#print axioms integer_perturbation
#print axioms least_core_integer_minimizer
#print axioms greatest_paid_maximizer
#print axioms greatest_closure_integer_minimizer
end Nightfall.AdaptiveSpectralRestoration
