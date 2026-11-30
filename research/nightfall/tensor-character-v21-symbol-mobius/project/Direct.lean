import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV21
open Finset
set_option maxHeartbeats 15000000

def freq {I G : Type*} [AddCommGroup G] (p : I → G) (S : Finset I) : G :=
  ∑ i ∈ S, p i

def Feasible {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (p : I → G) (S T : Finset I) : Prop :=
  T ⊆ S ∧ freq p T = freq p S

def Earlier {I : Type*} [LinearOrder I] (A B : Finset I) : Prop :=
  ∃ i, i ∈ A ∧ i ∉ B ∧ ∀ j < i, (j ∈ A ↔ j ∈ B)

def Better {I : Type*} [LinearOrder I] (A B : Finset I) : Prop :=
  A.card < B.card ∨ A.card = B.card ∧ Earlier A B

theorem earlier_irrefl {I : Type*} [LinearOrder I] (A : Finset I) : ¬ Earlier A A := by
  rintro ⟨i,hi,hnot,_⟩
  exact hnot hi

theorem earlier_trans {I : Type*} [LinearOrder I] {A B C : Finset I}
    (hAB : Earlier A B) (hBC : Earlier B C) : Earlier A C := by
  obtain ⟨i,hiA,hiB,hi⟩ := hAB
  obtain ⟨j,hjB,hjC,hj⟩ := hBC
  rcases lt_trichotomy i j with hij | he | hji
  · refine ⟨i,hiA,fun hc => hiB ((hj i hij).mpr hc),?_⟩
    intro k hk
    exact (hi k hk).trans (hj k (lt_trans hk hij))
  · subst j
    exact False.elim (hiB hjB)
  · refine ⟨j,(hi j hji).mpr hjB,hjC,?_⟩
    intro k hk
    exact (hi k (lt_trans hk hji)).trans (hj k hk)

theorem earlier_total {I : Type*} [LinearOrder I] {A B : Finset I}
    (h : A ≠ B) : Earlier A B ∨ Earlier B A := by
  classical
  let D := (A ∪ B).filter (fun i => ¬ (i ∈ A ↔ i ∈ B))
  have hn : D.Nonempty := by
    by_contra he
    apply h
    ext i
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B
    · exact iff_of_true ha hb
    · exfalso
      exact he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl ha),by simp [ha,hb]⟩⟩
    · exfalso
      exact he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr hb),by simp [ha,hb]⟩⟩
    · exact iff_of_false ha hb
  let i := D.min' hn
  have hm : i ∈ D := Finset.min'_mem D hn
  have hi := Finset.mem_filter.mp hm
  have hprior : ∀ j < i, (j ∈ A ↔ j ∈ B) := by
    intro j hj
    by_contra hneq
    have hmem : j ∈ A ∪ B := by
      by_contra hh
      have ha : j ∉ A := fun ha => hh (Finset.mem_union.mpr (Or.inl ha))
      have hb : j ∉ B := fun hb => hh (Finset.mem_union.mpr (Or.inr hb))
      exact hneq (iff_of_false ha hb)
    have hjD : j ∈ D := Finset.mem_filter.mpr ⟨hmem,hneq⟩
    exact (not_le_of_gt hj) (Finset.min'_le D j hjD)
  rcases Finset.mem_union.mp hi.1 with ha | hb
  · left
    exact ⟨i,ha,fun hb => hi.2 (iff_of_true ha hb),hprior⟩
  · right
    exact ⟨i,hb,fun ha => hi.2 (iff_of_true ha hb),fun j hj => (hprior j hj).symm⟩

theorem better_irrefl {I : Type*} [LinearOrder I] (A : Finset I) : ¬ Better A A := by
  rintro (h | ⟨_,h⟩)
  · exact (lt_irrefl _ h)
  · exact earlier_irrefl A h

theorem better_trans {I : Type*} [LinearOrder I] {A B C : Finset I}
    (hAB : Better A B) (hBC : Better B C) : Better A C := by
  rcases hAB with h | ⟨h,e⟩ <;> rcases hBC with k | ⟨k,f⟩
  · exact Or.inl (lt_trans h k)
  · exact Or.inl (h.trans_le k.le)
  · exact Or.inl (h.le.trans_lt k)
  · exact Or.inr ⟨h.trans k,earlier_trans e f⟩

theorem better_total {I : Type*} [LinearOrder I] {A B : Finset I}
    (h : A ≠ B) : Better A B ∨ Better B A := by
  rcases lt_trichotomy A.card B.card with hlt | he | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases earlier_total h with ha | hb
    · exact Or.inl (Or.inr ⟨he,ha⟩)
    · exact Or.inr (Or.inr ⟨he.symm,hb⟩)
  · exact Or.inr (Or.inl hgt)

theorem finite_best {I : Type*} [LinearOrder I] (C : Finset (Finset I))
    (hne : C.Nonempty) : ∃ A ∈ C, ∀ B ∈ C, ¬ Better B A := by
  classical
  induction C using Finset.induction_on with
  | empty => simp at hne
  | @insert a C ha ih =>
    by_cases hc : C.Nonempty
    · obtain ⟨b,hb,hbest⟩ := ih hc
      by_cases hab : Better a b
      · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
        intro t ht hta
        rcases Finset.mem_insert.mp ht with he | ht
        · subst t
          exact better_irrefl _ hta
        · exact hbest t ht (better_trans hta hab)
      · refine ⟨b,Finset.mem_insert_of_mem hb,?_⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with he | ht
        · simpa [he] using hab
        · exact hbest t ht
    · have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
      refine ⟨a,Finset.mem_insert_self _ _,?_⟩
      intro t ht
      have hta : t = a := by simpa [he] using ht
      subst t
      exact better_irrefl a

def Best {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (S R : Finset I) : Prop :=
  Feasible p S R ∧ ∀ T, Feasible p S T → ¬ Better T R

theorem best_exists {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (S : Finset I) : ∃ R, Best p S R := by
  classical
  let C := S.powerset.filter (fun T => freq p T = freq p S)
  have hm : ∀ T, T ∈ C ↔ Feasible p S T := by
    intro T
    simp [C,Feasible]
  have hn : C.Nonempty := ⟨S,(hm S).mpr ⟨Finset.Subset.refl S,rfl⟩⟩
  obtain ⟨R,hR,hbest⟩ := finite_best C hn
  exact ⟨R,(hm R).mp hR,fun T hT => hbest T ((hm T).mpr hT)⟩

theorem best_unique {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (S A B : Finset I) (ha : Best p S A) (hb : Best p S B) : A = B := by
  by_contra h
  rcases better_total h with hAB | hBA
  · exact hb.2 A ha.1 hAB
  · exact ha.2 B hb.1 hBA

noncomputable def reduce {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (S : Finset I) : Finset I := Classical.choose (best_exists p S)

theorem reduce_best {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (S : Finset I) : Best p S (reduce p S) :=
  Classical.choose_spec (best_exists p S)

def Primitive {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (p : I → G) (S : Finset I) : Prop :=
  ∀ C : Finset I, C ⊆ S → C.Nonempty → freq p C ≠ 0

theorem reduce_primitive {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (S : Finset I) : Primitive p (reduce p S) := by
  classical
  let R := reduce p S
  have hr : Best p S R := reduce_best p S
  intro C hC hn hz
  change C ⊆ R at hC
  have hs := Finset.sum_sdiff (s₁ := C) (s₂ := R) (f := p) hC
  change freq p (R \ C) + freq p C = freq p R at hs
  rw [hz,add_zero] at hs
  have hc : (R \ C).card + C.card = R.card := Finset.card_sdiff_add_card_eq_card hC
  have hpos : 0 < C.card := Finset.card_pos.mpr hn
  have hf : Feasible p S (R \ C) :=
    ⟨Finset.sdiff_subset.trans hr.1.1,hs.trans hr.1.2⟩
  have hlt : (R \ C).card < R.card := by omega
  exact hr.2 _ hf (Or.inl hlt)

theorem reduce_fixed {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (S : Finset I) (hp : Primitive p S) : reduce p S = S := by
  classical
  have hr := reduce_best p S
  by_contra h
  have hd : (S \ reduce p S).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    apply h
    apply Finset.Subset.antisymm hr.1.1
    intro i hi
    by_contra hiR
    have hiD : i ∈ S \ reduce p S := Finset.mem_sdiff.mpr ⟨hi,hiR⟩
    simp [he] at hiD
  have hs := Finset.sum_sdiff (s₁ := reduce p S) (s₂ := S) (f := p) hr.1.1
  change freq p (S \ reduce p S) + freq p (reduce p S) = freq p S at hs
  rw [hr.1.2] at hs
  exact hp _ Finset.sdiff_subset hd (add_right_cancel (hs.trans (zero_add _).symm))

theorem reduce_idempotent {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (S : Finset I) : reduce p (reduce p S) = reduce p S :=
  reduce_fixed p _ (reduce_primitive p S)

theorem freq_union {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (p : I → G) (A B : Finset I) (h : Disjoint A B) :
    freq p (A ∪ B) = freq p A + freq p B := Finset.sum_union h

theorem split_inter {I : Type*} [DecidableEq I] {T A B : Finset I}
    (h : T ⊆ A ∪ B) : (T ∩ A) ∪ (T ∩ B) = T := by
  ext i
  constructor
  · intro hi
    rcases Finset.mem_union.mp hi with hi | hi <;> exact (Finset.mem_inter.mp hi).1
  · intro hi
    rcases Finset.mem_union.mp (h hi) with ha | hb
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hi,ha⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hi,hb⟩))

abbrev F2 := ZMod 2
noncomputable def rowSpan {I P : Type*} (p : I → P → F2) (A : Finset I) :
    Submodule F2 (P → F2) := Submodule.span F2 (p '' (A : Set I))

theorem freq_mem_span {I P : Type*} [DecidableEq I] (p : I → P → F2)
    (A U : Finset I) (h : U ⊆ A) : freq p U ∈ rowSpan p A := by
  unfold freq
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.subset_span ⟨i,h hi,rfl⟩

theorem feasible_split {I P : Type*} [LinearOrder I] (p : I → P → F2)
    (A B T : Finset I) (hd : Disjoint A B)
    (hs : Disjoint (rowSpan p A) (rowSpan p B))
    (ht : Feasible p (A ∪ B) T) :
    Feasible p A (T ∩ A) ∧ Feasible p B (T ∩ B) := by
  classical
  have hU : T ∩ A ⊆ A := Finset.inter_subset_right
  have hV : T ∩ B ⊆ B := Finset.inter_subset_right
  have hh : freq p (T ∩ A) + freq p (T ∩ B) = freq p A + freq p B := by
    rw [← freq_union p _ _ (hd.mono hU hV),split_inter ht.1,ht.2,freq_union p A B hd]
  have hz : (freq p (T ∩ A) - freq p A) + (freq p (T ∩ B) - freq p B) = 0 := by
    calc
      _ = (freq p (T ∩ A) + freq p (T ∩ B)) - (freq p A + freq p B) := by abel
      _ = 0 := by rw [hh,sub_self]
  have hmA := (rowSpan p A).sub_mem (freq_mem_span p A _ hU)
    (freq_mem_span p A A (Finset.Subset.refl A))
  have hmB := (rowSpan p B).sub_mem (freq_mem_span p B _ hV)
    (freq_mem_span p B B (Finset.Subset.refl B))
  have he := eq_neg_of_add_eq_zero_left hz
  have hm : freq p (T ∩ A) - freq p A ∈ rowSpan p A ⊓ rowSpan p B :=
    ⟨hmA,by rw [he]; exact (rowSpan p B).neg_mem hmB⟩
  rw [hs.eq_bot] at hm
  have hzA : freq p (T ∩ A) - freq p A = 0 := by simpa using hm
  have hzB : freq p (T ∩ B) - freq p B = 0 := by simpa [hzA] using hz
  exact ⟨⟨hU,sub_eq_zero.mp hzA⟩,⟨hV,sub_eq_zero.mp hzB⟩⟩

theorem earlier_component {I : Type*} [LinearOrder I]
    {A B R V T : Finset I} (hd : Disjoint A B) (hr : R ⊆ A) (hv : V ⊆ B)
    (ht : T ⊆ A ∪ B) (he : Earlier T (R ∪ V)) :
    Earlier (T ∩ A) R ∨ Earlier (T ∩ B) V := by
  obtain ⟨i,hiT,hiRV,hprior⟩ := he
  rcases Finset.mem_union.mp (ht hiT) with hiA | hiB
  · left
    refine ⟨i,Finset.mem_inter.mpr ⟨hiT,hiA⟩,
      fun hi => hiRV (Finset.mem_union.mpr (Or.inl hi)),?_⟩
    intro j hj
    constructor
    · intro hjT
      rcases Finset.mem_union.mp ((hprior j hj).mp (Finset.mem_inter.mp hjT).1) with hjR | hjV
      · exact hjR
      · exact False.elim (Finset.disjoint_left.mp hd (Finset.mem_inter.mp hjT).2 (hv hjV))
    · intro hjR
      exact Finset.mem_inter.mpr ⟨(hprior j hj).mpr (Finset.mem_union.mpr (Or.inl hjR)),hr hjR⟩
  · right
    refine ⟨i,Finset.mem_inter.mpr ⟨hiT,hiB⟩,
      fun hi => hiRV (Finset.mem_union.mpr (Or.inr hi)),?_⟩
    intro j hj
    constructor
    · intro hjT
      rcases Finset.mem_union.mp ((hprior j hj).mp (Finset.mem_inter.mp hjT).1) with hjR | hjV
      · exact False.elim (Finset.disjoint_left.mp hd (hr hjR) (Finset.mem_inter.mp hjT).2)
      · exact hjV
    · intro hjV
      exact Finset.mem_inter.mpr ⟨(hprior j hj).mpr (Finset.mem_union.mpr (Or.inr hjV)),hv hjV⟩

theorem reduce_direct_sum {I P : Type*} [LinearOrder I] (p : I → P → F2)
    (A B : Finset I) (hd : Disjoint A B)
    (hs : Disjoint (rowSpan p A) (rowSpan p B)) :
    reduce p (A ∪ B) = reduce p A ∪ reduce p B := by
  classical
  let R := reduce p A
  let V := reduce p B
  have hr : Best p A R := reduce_best p A
  have hv : Best p B V := reduce_best p B
  have hdis : Disjoint R V := hd.mono hr.1.1 hv.1.1
  have hbest : Best p (A ∪ B) (R ∪ V) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union.mpr (Or.inl (hr.1.1 hi))
      · exact Finset.mem_union.mpr (Or.inr (hv.1.1 hi))
    · rw [freq_union p R V hdis,freq_union p A B hd,hr.1.2,hv.1.2]
    · intro T ht hbetter
      obtain ⟨hU,hW⟩ := feasible_split p A B T hd hs ht
      have hcU : R.card ≤ (T ∩ A).card := by
        by_contra h
        exact hr.2 _ hU (Or.inl (Nat.lt_of_not_ge h))
      have hcW : V.card ≤ (T ∩ B).card := by
        by_contra h
        exact hv.2 _ hW (Or.inl (Nat.lt_of_not_ge h))
      have hdT : Disjoint (T ∩ A) (T ∩ B) := hd.mono Finset.inter_subset_right Finset.inter_subset_right
      have hcT : T.card = (T ∩ A).card + (T ∩ B).card := by
        rw [← Finset.card_union_of_disjoint hdT,split_inter ht.1]
      have hcRV := Finset.card_union_of_disjoint hdis
      rcases hbetter with hlt | ⟨he,hearly⟩
      · omega
      · have heU : (T ∩ A).card = R.card := by omega
        have heW : (T ∩ B).card = V.card := by omega
        rcases earlier_component hd hr.1.1 hv.1.1 ht.1 hearly with h | h
        · exact hr.2 _ hU (Or.inr ⟨heU,h⟩)
        · exact hv.2 _ hW (Or.inr ⟨heW,h⟩)
  exact best_unique p (A ∪ B) _ _ (reduce_best p _) hbest

def directNormExp (d : ℕ) : ℕ := d - 2
def directQueryExp (d : ℕ) : ℕ := 2*d - 2 + 2*directNormExp d
def smallQueryExp (d : ℕ) : ℕ := d - 1 + 2*directNormExp d

theorem direct_exponent (d : ℕ) (hd : 2 ≤ d) : directQueryExp d = 4*d-6 := by
  unfold directQueryExp directNormExp
  omega

theorem quantum_exponent (T : ℕ) (hT : 1 ≤ T) : directQueryExp (2*T) = 8*T-6 := by
  rw [direct_exponent _ (by omega)]
  omega

theorem direct_exponent_table :
    smallQueryExp 2 = 1 ∧ smallQueryExp 4 = 7 ∧ directQueryExp 6 = 18 ∧
      directQueryExp 8 = 26 ∧ directQueryExp 10 = 34 ∧ directQueryExp 12 = 42 := by
  decide


-- Actual pointwise sign-function symbols from manuscript §5.2.
-- Defined over ℝ on arbitrary coordinate assignments, hence also on signs.
noncomputable def symbol {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (S : Finset I) (x : I → ℝ) : ℝ :=
  ∏ i ∈ S \ reduce p S, x i

theorem symbol_support {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (S : Finset I) (x y : I → ℝ)
    (h : ∀ i ∈ S, x i = y i) :
    symbol p S x = symbol p S y := by
  unfold symbol
  apply Finset.prod_congr rfl
  intro i hi
  exact h i (Finset.mem_sdiff.mp hi).1

theorem symbol_frequency_zero {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (S : Finset I) :
    freq p (S \ reduce p S) = 0 := by
  have hr := reduce_best p S
  have h := Finset.sum_sdiff (s₁ := reduce p S) (s₂ := S) (f := p) hr.1.1
  change freq p (S \ reduce p S) + freq p (reduce p S) = freq p S at h
  rw [hr.1.2] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

theorem symbol_factor {I P : Type*} [LinearOrder I] (p : I → P → F2)
    (A B : Finset I) (hd : Disjoint A B)
    (hs : Disjoint (rowSpan p A) (rowSpan p B)) (x : I → ℝ) :
    symbol p (A ∪ B) x = symbol p A x * symbol p B x := by
  classical
  have ha := (reduce_best p A).1.1
  have hb := (reduce_best p B).1.1
  have he : (A ∪ B) \ (reduce p A ∪ reduce p B) =
      (A \ reduce p A) ∪ (B \ reduce p B) := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro ⟨hi,hn⟩
      rcases hi with hi | hi
      · exact Or.inl ⟨hi,fun h => hn (Or.inl h)⟩
      · exact Or.inr ⟨hi,fun h => hn (Or.inr h)⟩
    · rintro (⟨hi,hn⟩ | ⟨hi,hn⟩)
      · exact ⟨Or.inl hi,fun h => h.elim hn
          (fun h => Finset.disjoint_left.mp hd hi (hb h))⟩
      · exact ⟨Or.inr hi,fun h => h.elim
          (fun h => Finset.disjoint_left.mp hd (ha h) hi) hn⟩
  unfold symbol
  rw [reduce_direct_sum p A B hd hs,he,Finset.prod_union (hd.mono Finset.sdiff_subset Finset.sdiff_subset)]

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.reduce_best
#print axioms Nightfall.TensorCharacterV21.reduce_primitive
#print axioms Nightfall.TensorCharacterV21.reduce_fixed
#print axioms Nightfall.TensorCharacterV21.reduce_idempotent
#print axioms Nightfall.TensorCharacterV21.feasible_split
#print axioms Nightfall.TensorCharacterV21.reduce_direct_sum
#print axioms Nightfall.TensorCharacterV21.direct_exponent
#print axioms Nightfall.TensorCharacterV21.quantum_exponent
#print axioms Nightfall.TensorCharacterV21.direct_exponent_table

#print axioms Nightfall.TensorCharacterV21.symbol_support
#print axioms Nightfall.TensorCharacterV21.symbol_frequency_zero
#print axioms Nightfall.TensorCharacterV21.symbol_factor
