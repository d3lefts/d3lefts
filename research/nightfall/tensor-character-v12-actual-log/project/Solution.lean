import LogSupport
namespace Nightfall.TensorCharacterV12.ActualLog
open Finset
open Nightfall.TensorCharacterV12.Wave5
set_option maxHeartbeats 15000000
theorem rowSpan_mono {I P : Type*} (p : I → P → F2) (A B : Finset I) (h : A ⊆ B) :
    rowSpan p A ≤ rowSpan p B := by
  apply Submodule.span_mono
  rintro x ⟨i,hi,rfl⟩
  exact ⟨i,h hi,rfl⟩

theorem primitive_union_iff {I P : Type*} [DecidableEq I]
    (p : I → P → F2) (A B : Finset I) (hd : Disjoint A B)
    (hspan : Disjoint (rowSpan p A) (rowSpan p B)) :
    Primitive p (A ∪ B) ↔ Primitive p A ∧ Primitive p B := by
  classical
  constructor
  · intro h
    exact ⟨fun C hC hn => h C (hC.trans Finset.subset_union_left) hn,
      fun C hC hn => h C (hC.trans Finset.subset_union_right) hn⟩
  · rintro ⟨hA,hB⟩ C hC hne hz
    let U := C ∩ A
    let V := C ∩ B
    have hU : U ⊆ A := Finset.inter_subset_right
    have hV : V ⊆ B := Finset.inter_subset_right
    have hdis : Disjoint U V := hd.mono hU hV
    have he : U ∪ V = C := by
      ext i
      constructor
      · intro hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact (Finset.mem_inter.mp hi).1
        · exact (Finset.mem_inter.mp hi).1
      · intro hi
        rcases Finset.mem_union.mp (hC hi) with hiA | hiB
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hi,hiA⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hi,hiB⟩))
    have hsum : (∑ i ∈ U,p i)+(∑ i ∈ V,p i) = 0 := by
      rw [← Finset.sum_union hdis,he]
      exact hz
    have hmemU : (∑ i ∈ U,p i) ∈ rowSpan p A := by
      apply Submodule.sum_mem
      intro i hi
      exact Submodule.subset_span ⟨i,hU hi,rfl⟩
    have hmemV : (∑ i ∈ V,p i) ∈ rowSpan p B := by
      apply Submodule.sum_mem
      intro i hi
      exact Submodule.subset_span ⟨i,hV hi,rfl⟩
    have hrel : (∑ i ∈ U,p i) = -(∑ i ∈ V,p i) := eq_neg_of_add_eq_zero_left hsum
    have hzU : (∑ i ∈ U,p i) = 0 := by
      have hm : (∑ i ∈ U,p i) ∈ rowSpan p B := by
        rw [hrel]
        exact (rowSpan p B).neg_mem hmemV
      have hh : (∑ i ∈ U,p i) ∈ rowSpan p A ⊓ rowSpan p B := ⟨hmemU,hm⟩
      rw [hspan.eq_bot] at hh
      simpa using hh
    have hzV : (∑ i ∈ V,p i) = 0 := by simpa [hzU] using hsum
    by_cases hu : U.Nonempty
    · exact hA U hU hu hzU
    · have h0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      have hv : V.Nonempty := by
        have hVC : V = C := by simpa [h0] using he
        rw [hVC]
        exact hne
      exact hB V hV hv hzV

theorem indicator_factor {I P : Type*} [DecidableEq I]
    (p : I → P → F2) (A B : Finset I) (hd : Disjoint A B)
    (hspan : Disjoint (rowSpan p A) (rowSpan p B)) :
    ind p (A ∪ B) = ind p A * ind p B := by
  classical
  have h := primitive_union_iff p A B hd hspan
  by_cases ha : Primitive p A <;> by_cases hb : Primitive p B <;> simp [ind,h,ha,hb]

theorem mobius_disjoint_factor {I : Type*} [DecidableEq I] (f g h : Finset I → ℚ)
    (A B : Finset I) (hd : Disjoint A B)
    (hh : ∀ U ⊆ A, ∀ V ⊆ B, h (U ∪ V) = f U * g V) :
    mobiusQ h (A ∪ B) = mobiusQ f A * mobiusQ g B := by
  classical
  unfold mobiusQ
  rw [Finset.sum_mul_sum,← Finset.sum_product']
  have decomp (U : Finset I) (hU : U ⊆ A ∪ B) : U ∩ A ∪ U ∩ B = U := by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact (Finset.mem_inter.mp hi).1
      · exact (Finset.mem_inter.mp hi).1
    · intro hi
      rcases Finset.mem_union.mp (hU hi) with hA | hB
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hi,hA⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hi,hB⟩))
  refine Finset.sum_bij (fun U _ => (U ∩ A,U ∩ B)) ?_ ?_ ?_ ?_
  · intro U _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro U hU V hV he
    rw [← decomp U (Finset.mem_powerset.mp hU),← decomp V (Finset.mem_powerset.mp hV)]
    exact congrArg₂ (· ∪ ·) (congrArg Prod.fst he) (congrArg Prod.snd he)
  · intro z hz
    obtain ⟨hU,hV⟩ := Finset.mem_product.mp hz
    have hA := Finset.mem_powerset.mp hU
    have hB := Finset.mem_powerset.mp hV
    refine ⟨z.1 ∪ z.2,Finset.mem_powerset.mpr ?_,Prod.ext ?_ ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union.mpr (Or.inl (hA hi))
      · exact Finset.mem_union.mpr (Or.inr (hB hi))
    · ext i
      simp only [Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨hi,hAi⟩
        rcases hi with hi | hi
        · exact hi
        · exact False.elim (Finset.disjoint_left.mp hd hAi (hB hi))
      · intro hi
        exact ⟨Or.inl hi,hA hi⟩
    · ext i
      simp only [Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨hi,hBi⟩
        rcases hi with hi | hi
        · exact False.elim (Finset.disjoint_left.mp hd (hA hi) hBi)
        · exact hi
      · intro hi
        exact ⟨Or.inr hi,hB hi⟩
  · intro U hU
    have he := decomp U (Finset.mem_powerset.mp hU)
    have hdis : Disjoint (U ∩ A) (U ∩ B) :=
      hd.mono Finset.inter_subset_right Finset.inter_subset_right
    have hc : U.card = (U ∩ A).card+(U ∩ B).card := by
      have h := Finset.card_union_of_disjoint hdis
      rw [he] at h
      exact h
    have hA := Finset.card_le_card (Finset.inter_subset_right : U ∩ A ⊆ A)
    have hB := Finset.card_le_card (Finset.inter_subset_right : U ∩ B ⊆ B)
    have hn : (A ∪ B).card-U.card = (A.card-(U ∩ A).card)+(B.card-(U ∩ B).card) := by
      rw [Finset.card_union_of_disjoint hd,hc]
      omega
    have hv := hh (U ∩ A) Finset.inter_subset_right (U ∩ B) Finset.inter_subset_right
    rw [he] at hv
    rw [hn,pow_add,hv]
    ring

theorem weight_factor {I P : Type*} [DecidableEq I]
    (p : I → P → F2) (A B : Finset I) (hd : Disjoint A B)
    (hspan : Disjoint (rowSpan p A) (rowSpan p B)) :
    ∀ U ⊆ A, ∀ V ⊆ B, w p (U ∪ V) = w p U*w p V := by
  intro U hU V hV
  unfold w
  apply mobius_disjoint_factor _ _ _ U V (hd.mono hU hV)
  intro U' hU' V' hV'
  have hUA := hU'.trans hU
  have hVB := hV'.trans hV
  exact indicator_factor p U' V' (hd.mono hUA hVB)
    (hspan.mono (rowSpan_mono p U' A hUA) (rowSpan_mono p V' B hVB))

theorem weight_empty {I G : Type*} [DecidableEq I] [AddCommGroup G] (p : I → G) : w p ∅ = 1 := by
  have hp : Primitive p ∅ := by
    intro C hC hn
    have he : C = ∅ := Finset.subset_empty.mp hC
    simp [he] at hn
  simp [w,mobiusQ,ind,hp]

theorem actual_log_disconnected {I P : Type*} [DecidableEq I]
    (p : I → P → F2) (A B : Finset I) (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) (hspan : Disjoint (rowSpan p A) (rowSpan p B)) :
    squareCoeff (PowerSeries.logOf (wSeries (w p) (A ∪ B))) (A ∪ B) = 0 := by
  exact Nightfall.TensorCharacterV12.LogSupport.log_disconnected_zero
    (w p) A B ha hb hd (weight_empty p) (weight_factor p A B hd hspan)

theorem mobiusQ_const_one {I : Type*} [DecidableEq I] (S : Finset I) (hS : S.Nonempty) :
    mobiusQ (fun _ => 1) S = 0 := by
  classical
  obtain ⟨a,ha⟩ := hS
  have he : {a} ∪ S.erase a = S := by
    simpa [Finset.singleton_union] using Finset.insert_erase ha
  have hd : Disjoint ({a} : Finset I) (S.erase a) := by simp
  have h := mobius_disjoint_factor (fun _ => 1) (fun _ => 1) (fun _ => 1)
    ({a} : Finset I) (S.erase a) hd (by intros; simp)
  rw [he] at h
  have h1 : mobiusQ (fun _ : Finset I => 1) {a} = 0 := by
    simp [mobiusQ,Finset.powerset_singleton]
  rw [h,h1,zero_mul]

theorem weight_primitive_zero {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (p : I → G) (S : Finset I) (hS : S.Nonempty) (hp : Primitive p S) :
    w p S = 0 := by
  have he : mobiusQ (ind p) S = mobiusQ (fun _ => 1) S := by
    unfold mobiusQ
    apply Finset.sum_congr rfl
    intro T hT
    have hprim : Primitive p T := fun C hC hn => hp C (hC.trans (Finset.mem_powerset.mp hT)) hn
    simp [ind,hprim]
  unfold w
  rw [he]
  exact mobiusQ_const_one S hS

theorem primitive_series_one {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (p : I → G) (S : Finset I) (hp : Primitive p S) :
    wSeries (w p) S = 1 := by
  classical
  unfold wSeries
  rw [Finset.sum_eq_single ∅]
  · simp [gradedMonomial,squareIndex,weight_empty]
  · intro T hT hne
    have hprim : Primitive p T := fun C hC hn => hp C (hC.trans (Finset.mem_powerset.mp hT)) hn
    rw [weight_primitive_zero p T (Finset.nonempty_iff_ne_empty.mpr hne) hprim]
    simp [gradedMonomial]
  · simp
end Nightfall.TensorCharacterV12.ActualLog
