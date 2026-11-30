import SymbolMobius
import LogSupport

namespace Nightfall.TensorCharacterV21
open Finset
open Nightfall.TensorCharacterV12.Wave2
open Nightfall.TensorCharacterV21.RealSeries
set_option maxHeartbeats 15000000

theorem mobius_disjoint_factor {I : Type*} [DecidableEq I] (f g h : Finset I → ℝ)
    (A B : Finset I) (hd : Disjoint A B)
    (hh : ∀ U ⊆ A, ∀ V ⊆ B, h (U ∪ V) = f U * g V) :
    mobius h (A ∪ B) = mobius f A * mobius g B := by
  classical
  unfold mobius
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


theorem symbol_mobius_factor {I P : Type*} [LinearOrder I]
    (p : I → P → F2) (x : I → ℝ) (A B : Finset I) (hd : Disjoint A B)
    (hs : Disjoint (rowSpan p A) (rowSpan p B)) :
    ∀ U ⊆ A, ∀ V ⊆ B, symbolMobius p x (U ∪ V) =
      symbolMobius p x U * symbolMobius p x V := by
  intro U hU V hV
  unfold symbolMobius
  apply mobius_disjoint_factor _ _ _ U V (hd.mono hU hV)
  intro C hC D hD
  have hCA := hC.trans hU
  have hDB := hD.trans hV
  have hmono (X Y : Finset I) (h : X ⊆ Y) : rowSpan p X ≤ rowSpan p Y := by
    apply Submodule.span_mono
    rintro a ⟨i,hi,rfl⟩
    exact ⟨i,h hi,rfl⟩
  exact symbol_factor p C D (hd.mono hCA hDB)
    (hs.mono (hmono C A hCA) (hmono D B hDB)) x

theorem symbol_mobius_empty {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (x : I → ℝ) : symbolMobius p x ∅ = 1 := by
  simp [symbolMobius,mobius,symbol]

theorem symbol_mobius_norm {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (x : I → ℝ) (hx : ∀ i, |x i| = 1) (S : Finset I) :
    |symbolMobius p x S| ≤ (2:ℝ)^S.card := by
  classical
  unfold symbolMobius mobius
  calc
    _ ≤ ∑ T ∈ S.powerset, |(-1:ℝ)^(S.card-T.card)*symbol p T x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _T ∈ S.powerset, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro T _
      simp [abs_mul,abs_pow,symbol,Finset.abs_prod,hx]
    _ = _ := by simp [Finset.card_powerset]

noncomputable def symbolLog {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (x : I → ℝ) (S : Finset I) : ℝ :=
  squareCoeff (PowerSeries.logOf (wSeries (symbolMobius p x) S)) S

theorem symbol_log_disconnected_zero {I P : Type*} [LinearOrder I]
    (p : I → P → F2) (x : I → ℝ) (A B : Finset I)
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (hs : Disjoint (rowSpan p A) (rowSpan p B)) :
    symbolLog p x (A ∪ B) = 0 :=
  RealLog.log_disconnected_zero (symbolMobius p x) A B ha hb hd
    (symbol_mobius_empty p x) (symbol_mobius_factor p x A B hd hs)

theorem mobius_const_one_zero {I : Type*} [DecidableEq I]
    (S : Finset I) (h : S.Nonempty) : mobius (fun _ => (1:ℝ)) S = 0 := by
  classical
  obtain ⟨a,ha⟩ := h
  have he : insert a (S.erase a) = S := Finset.insert_erase ha
  rw [← he,mobius_insert _ _ _ (by simp)]
  simp

theorem symbol_mobius_primitive_zero {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (x : I → ℝ) (S : Finset I) (hn : S.Nonempty) (hp : Primitive p S) :
    symbolMobius p x S = 0 := by
  classical
  have he : symbolMobius p x S = mobius (fun _ => (1:ℝ)) S := by
    unfold symbolMobius mobius
    apply Finset.sum_congr rfl
    intro T hT
    have hprim : Primitive p T := fun C hC hne => hp C (hC.trans (Finset.mem_powerset.mp hT)) hne
    simp [symbol,reduce_fixed p T hprim]
  rw [he]
  exact mobius_const_one_zero S hn

theorem primitive_symbol_series_one {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (x : I → ℝ) (S : Finset I) (hp : Primitive p S) :
    wSeries (symbolMobius p x) S = 1 := by
  classical
  unfold wSeries
  rw [Finset.sum_eq_single ∅]
  · simp [gradedMonomial,squareIndex,symbol_mobius_empty]
  · intro T hT hne
    have hprim : Primitive p T := fun C hC hn => hp C (hC.trans (Finset.mem_powerset.mp hT)) hn
    rw [symbol_mobius_primitive_zero p x T (Finset.nonempty_iff_ne_empty.mpr hne) hprim]
    simp [gradedMonomial]
  · simp

theorem primitive_symbol_log_zero {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (x : I → ℝ) (S : Finset I) (hp : Primitive p S) :
    symbolLog p x S = 0 := by
  unfold symbolLog
  rw [primitive_symbol_series_one p x S hp]
  have h : PowerSeries.logOf (1 : PowerSeries (MvPolynomial I ℝ)) = 0 := by
    rw [PowerSeries.logOf_eq,sub_self]
    simp [PowerSeries.constantCoeff_log]
  rw [h]
  simp [squareCoeff]

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.symbol_mobius_factor
#print axioms Nightfall.TensorCharacterV21.symbol_mobius_empty
#print axioms Nightfall.TensorCharacterV21.symbol_mobius_norm
#print axioms Nightfall.TensorCharacterV21.symbol_log_disconnected_zero
#print axioms Nightfall.TensorCharacterV21.symbol_mobius_primitive_zero
#print axioms Nightfall.TensorCharacterV21.primitive_symbol_series_one
#print axioms Nightfall.TensorCharacterV21.primitive_symbol_log_zero
