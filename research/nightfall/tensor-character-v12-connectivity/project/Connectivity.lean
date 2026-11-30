import Models

namespace Nightfall.TensorCharacterV12.Wave4
open Finset
set_option maxHeartbeats 10000000
theorem span_sum_compl {I P : Type*} [Fintype I] [DecidableEq I]
    (p : I → P → F2) (A : Finset I) :
    rowSpan p A ⊔ rowSpan p Aᶜ = Submodule.span F2 (Set.range p) := by
  classical
  unfold rowSpan
  rw [← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) <;> exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    by_cases h : i ∈ A
    · exact Or.inl ⟨i,h,rfl⟩
    · exact Or.inr ⟨i,by simpa using h,rfl⟩

theorem relation_split_iff_disjoint {I P : Type*} [Fintype I] [DecidableEq I]
    (p : I → P → F2) (A : Finset I) :
    Splits p A ↔ Disjoint (rowSpan p A) (rowSpan p Aᶜ) := by
  classical
  constructor
  · intro hs
    rw [disjoint_iff]
    apply (Submodule.eq_bot_iff _).mpr
    intro z hz
    have hA : z ∈ rowSpan p A := hz.1
    have hB : z ∈ rowSpan p Aᶜ := hz.2
    obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (R := F2)).mp hA
    obtain ⟨b,hb⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (R := F2)).mp hB
    let c : I → F2 := fun i => if i ∈ A then a i else -b i
    have hca (x : P) : (∑ i ∈ A, c i*p i x) = z x := by
      calc
        _ = ∑ i ∈ A, a i*p i x := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [c,hi]
        _ = _ := by
          simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun ha x
    have hcb (x : P) : (∑ i ∈ Aᶜ, c i*p i x) = -z x := by
      calc
        _ = ∑ i ∈ Aᶜ, -(b i*p i x) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hni : i ∉ A := Finset.mem_compl.mp hi
          simp [c,hni]
        _ = _ := by
          rw [Finset.sum_neg_distrib]
          congr 1
          simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hb x
    have hc (x : P) : ∑ i, c i*p i x = 0 := by
      rw [← Finset.sum_add_sum_compl A, hca x,hcb x,add_neg_cancel]
    funext x
    rw [← hca x,hs c hc x]
    rfl
  · intro hd c hc x
    let z : P → F2 := ∑ i ∈ A, c i • p i
    let w : P → F2 := ∑ i ∈ Aᶜ, c i • p i
    have hz : z ∈ rowSpan p A := by
      apply (Submodule.mem_span_image_finset_iff_exists_fun' (R := F2)).mpr
      exact ⟨c,rfl⟩
    have hw : w ∈ rowSpan p Aᶜ := by
      apply (Submodule.mem_span_image_finset_iff_exists_fun' (R := F2)).mpr
      exact ⟨c,rfl⟩
    have hsum : z+w = 0 := by
      dsimp [z,w]
      rw [Finset.sum_add_sum_compl]
      funext y
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hc y
    have he : z = -w := eq_neg_of_add_eq_zero_left hsum
    have hzB : z ∈ rowSpan p Aᶜ := by
      rw [he]
      exact (rowSpan p Aᶜ).neg_mem hw
    have hzero : z = 0 := by
      have hh : z ∈ rowSpan p A ⊓ rowSpan p Aᶜ := ⟨hz,hzB⟩
      rw [hd.eq_bot] at hh
      exact Submodule.mem_bot.mp hh
    simpa only [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hzero x

theorem relation_split_iff_rank_additive {I P : Type*} [Fintype I] [DecidableEq I]
    [Fintype P] (p : I → P → F2) (A : Finset I) :
    Splits p A ↔ rowRank p =
      Module.finrank F2 (rowSpan p A) + Module.finrank F2 (rowSpan p Aᶜ) := by
  rw [relation_split_iff_disjoint,disjoint_iff]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (rowSpan p A) (rowSpan p Aᶜ)
  rw [span_sum_compl] at h
  change rowRank p + Module.finrank F2 (rowSpan p A ⊓ rowSpan p Aᶜ) =
      Module.finrank F2 (rowSpan p A) + Module.finrank F2 (rowSpan p Aᶜ) at h
  constructor
  · intro he
    rw [he,finrank_bot,add_zero] at h
    exact h
  · intro he
    apply Submodule.finrank_eq_zero.mp
    omega

theorem connected_iff_rank_connected {I P : Type*} [Fintype I] [DecidableEq I]
    [Fintype P] (p : I → P → F2) :
    Connected p ↔ ∀ A : Finset I, A.Nonempty → A ≠ univ →
      rowRank p ≠ Module.finrank F2 (rowSpan p A) +
        Module.finrank F2 (rowSpan p Aᶜ) := by
  constructor
  · intro h A hne hpr he
    exact h A hne hpr ((relation_split_iff_rank_additive p A).mpr he)
  · intro h A hne hpr hs
    exact h A hne hpr ((relation_split_iff_rank_additive p A).mp hs)

theorem independent_relation_splits {I P : Type*} [Fintype I]
    (p : I → P → F2) (hi : LinearIndependent F2 p) (A : Finset I) :
    Splits p A := by
  intro c hc x
  have hz : ∑ i, c i • p i = 0 := by
    funext y
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hc y
  have hzero := (Fintype.linearIndependent_iff.mp hi) c hz
  simp [hzero]

theorem connected_rank_strict {I P : Type*} [Fintype I] [DecidableEq I]
    (p : I → P → F2) (h : Connected p)
    (hcard : 1 < Fintype.card I) : rowRank p < Fintype.card I := by
  classical
  have hdep : ¬ LinearIndependent F2 p := by
    intro hi
    haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    let i : I := Classical.choice inferInstance
    have hpr : ({i} : Finset I) ≠ univ := by
      intro he
      have hc := congrArg Finset.card he
      simp at hc
      omega
    exact h {i} (by simp) hpr (independent_relation_splits p hi {i})
  obtain ⟨B,a,ha,hsp,hli⟩ := exists_linearIndependent' F2 p
  letI : Finite B := Finite.of_injective a ha
  letI : Fintype B := Fintype.ofFinite B
  have hns : ¬ Function.Surjective a := by
    intro hs
    let e : B ≃ I := Equiv.ofBijective a ⟨ha,hs⟩
    exact hdep ((linearIndependent_equiv e).mp hli)
  unfold rowRank
  rw [← hsp,finrank_span_eq_card hli]
  exact Fintype.card_lt_of_injective_not_surjective a ha hns

end Nightfall.TensorCharacterV12.Wave4
