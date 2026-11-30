import NullityProjection
import Mathlib.FieldTheory.Finite.Basic

/-! Actual binary kernel of a row support. Using zero-extended coefficients
keeps all kernels in a common vector space, so strict nullity descent follows
from strict submodule inclusion. -/
namespace Nightfall.TC31
open Finset
open Nightfall.TensorCharacterV21 (Binary binary_cases)
open Nightfall.TensorCharacterV12.Wave6
noncomputable section
set_option maxHeartbeats 20000000
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

def indicator (S : Finset I) : I → Binary := fun i => if i ∈ S then 1 else 0

def coeffSupport (v : I → Binary) : Finset I := univ.filter (fun i => v i ≠ 0)

theorem support_indicator (S : Finset I) : coeffSupport (indicator S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [coeffSupport,indicator,hi]

theorem indicator_support (v : I → Binary) : indicator (coeffSupport v) = v := by
  funext i
  rcases binary_cases (v i) with hi | hi <;> simp [indicator,coeffSupport,hi]

def supportedKer (a : I → P → Binary) (S : Finset I) : Submodule Binary (I → Binary) where
  carrier := {v | (∀ i ∉ S, v i = 0) ∧ (∑ i, v i • a i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (∀ i ∉ S, (x+y) i=0) ∧ (∑ i,(x+y) i • a i)=0
    change (∀ i ∉ S,x i=0) ∧ (∑ i,x i • a i)=0 at hx
    change (∀ i ∉ S,y i=0) ∧ (∑ i,y i • a i)=0 at hy
    exact ⟨fun i hi => by simp [hx.1 i hi,hy.1 i hi],
      by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib,hx.2,hy.2]⟩
  smul_mem' := by
    intro r x hx
    change (∀ i ∉ S, (r • x) i=0) ∧ (∑ i,(r • x) i • a i)=0
    change (∀ i ∉ S,x i=0) ∧ (∑ i,x i • a i)=0 at hx
    refine ⟨fun i hi => by simp [hx.1 i hi],?_⟩
    rcases binary_cases r with hr | hr
    · rw [hr]; simp
    · rw [hr]; simpa using hx.2

def nullity (a : I → P → Binary) (S : Finset I) : ℕ :=
  Module.finrank Binary (supportedKer a S)

def zeroSets (a : I → P → Binary) (S : Finset I) : Finset (Finset I) :=
  S.powerset.filter (fun T => frequency a T = 0)

theorem mem_zeroSets (a : I → P → Binary) (S T : Finset I) :
    T ∈ zeroSets a S ↔ T ⊆ S ∧ frequency a T = 0 := by simp [zeroSets]

theorem linear_comb_indicator (a : I → P → Binary) (S : Finset I) :
    (∑ i, indicator S i • a i) = frequency a S := by
  classical
  simp only [indicator, ite_smul, one_smul, zero_smul, frequency]
  rw [← Finset.sum_filter]
  simp

theorem sum_complement (a : I → P → Binary) (S T : Finset I) (h : T ⊆ S) :
    frequency a (S \ T) + frequency a T = frequency a S :=
  Finset.sum_sdiff h

theorem complement_twice (S T : Finset I) (h : T ⊆ S) :
    S \ (S \ T) = T := by
  ext i
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hi,hn⟩
    by_contra ht
    exact hn ⟨hi,ht⟩
  · intro hi
    exact ⟨h hi,fun h' => h'.2 hi⟩

theorem complement_retained_zero (a : I → P → Binary) (S T : Finset I)
    (h : T ∈ retained a S) : S \ T ∈ zeroSets a S := by
  obtain ⟨hsub,hfreq⟩ := (mem_retained a S T).mp h
  have hsum := sum_complement a S T hsub
  rw [hfreq] at hsum
  exact (mem_zeroSets a S _).mpr ⟨Finset.sdiff_subset,
    add_right_cancel (hsum.trans (zero_add _).symm)⟩

theorem complement_zero_retained (a : I → P → Binary) (S T : Finset I)
    (h : T ∈ zeroSets a S) : S \ T ∈ retained a S := by
  obtain ⟨hsub,hfreq⟩ := (mem_zeroSets a S T).mp h
  have hsum := sum_complement a S T hsub
  rw [hfreq,add_zero] at hsum
  exact (mem_retained a S _).mpr ⟨Finset.sdiff_subset,hsum⟩

def retainedEquivZero (a : I → P → Binary) (S : Finset I) :
    (retained a S) ≃ (zeroSets a S) where
  toFun T := ⟨S \ T.val,complement_retained_zero a S T.val T.property⟩
  invFun T := ⟨S \ T.val,complement_zero_retained a S T.val T.property⟩
  left_inv T := Subtype.ext (complement_twice S T.val ((mem_retained a S T.val).mp T.property).1)
  right_inv T := Subtype.ext (complement_twice S T.val ((mem_zeroSets a S T.val).mp T.property).1)

def zeroEquivKer (a : I → P → Binary) (S : Finset I) :
    (zeroSets a S) ≃ supportedKer a S where
  toFun T := ⟨indicator T.val,by
    obtain ⟨hsub,hz⟩ := (mem_zeroSets a S T.val).mp T.property
    change (∀ i ∉ S,indicator T.val i=0) ∧ (∑ i,indicator T.val i • a i)=0
    exact ⟨fun i hi => by
      have hit : i ∉ T.val := fun h => hi (hsub h)
      exact if_neg hit,
      (linear_comb_indicator a T.val).trans hz⟩⟩
  invFun v := ⟨coeffSupport v.val,by
    have hv := v.property
    change (∀ i ∉ S,v.val i=0) ∧ (∑ i,v.val i • a i)=0 at hv
    apply (mem_zeroSets a S _).mpr
    refine ⟨?_,?_⟩
    · intro i hi
      by_contra hn
      exact (Finset.mem_filter.mp hi).2 (hv.1 i hn)
    · rw [← linear_comb_indicator,indicator_support]
      exact hv.2⟩
  left_inv T := Subtype.ext (support_indicator T.val)
  right_inv v := Subtype.ext (indicator_support v.val)

theorem nullity_count (a : I → P → Binary) (S : Finset I) :
    nullityCount a S = 2^(nullity a S) := by
  classical
  letI : Fintype (supportedKer a S) := Fintype.ofFinite _
  have h := Fintype.card_congr ((retainedEquivZero a S).trans (zeroEquivKer a S))
  let b := Module.finBasis Binary (supportedKer a S)
  have hcard : Fintype.card (supportedKer a S) = 2^(nullity a S) := by
    calc
      _ = Fintype.card (Fin (nullity a S) → Binary) :=
        Fintype.card_congr b.equivFun.toEquiv
      _ = _ := by simp [Binary]
  simpa only [Fintype.card_coe, nullityCount] using h.trans hcard

theorem ker_mono (a : I → P → Binary) (S T : Finset I) (h : T ⊆ S) :
    supportedKer a T ≤ supportedKer a S := by
  intro v hv
  change (∀ i ∉ T,v i=0) ∧ (∑ i,v i • a i)=0 at hv
  exact ⟨fun i hi => hv.1 i (fun ht => hi (h ht)),hv.2⟩

theorem actual_nullity_drop (a : I → P → Binary) (S T : Finset I)
    (h : T ∈ retained a S) (hne : T ≠ S) : nullity a T < nullity a S := by
  obtain ⟨hsub,hfreq⟩ := (mem_retained a S T).mp h
  have hz := (mem_zeroSets a S _).mp (complement_retained_zero a S T h)
  have hproper : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩
  have hN : (S \ T).Nonempty := by
    by_contra hn
    have he : S \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    apply hne
    apply Finset.Subset.antisymm hsub
    intro i hi
    by_contra hit
    have hm : i ∈ S \ T := Finset.mem_sdiff.mpr ⟨hi,hit⟩
    rw [he] at hm
    exact Finset.notMem_empty i hm
  obtain ⟨i,hi⟩ := hN
  let v := indicator (S \ T)
  have hvS : v ∈ supportedKer a S := by
    change (∀ j ∉ S,v j=0) ∧ (∑ j,v j • a j)=0
    exact ⟨fun j hj => by simp [v,indicator,Finset.mem_sdiff,hj],
      (linear_comb_indicator a _).trans hz.2⟩
  have hvT : v ∉ supportedKer a T := by
    intro hv
    change (∀ j ∉ T,v j=0) ∧ (∑ j,v j • a j)=0 at hv
    have hzero := hv.1 i (Finset.mem_sdiff.mp hi).2
    simp [v,indicator,hi] at hzero
  have hlt : supportedKer a T < supportedKer a S := by
    apply lt_of_le_of_ne (ker_mono a S T hsub)
    intro he
    apply hvT
    rw [he]
    exact hvS
  exact Submodule.finrank_lt_finrank_of_lt hlt

theorem nullity_le_card (a : I → P → Binary) (S : Finset I) :
    nullity a S ≤ S.card := by
  have hc : nullityCount a S ≤ S.powerset.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [nullity_count,Finset.card_powerset] at hc
  by_contra! h
  have hh := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h
  omega

theorem nullity_zero_primitive (a : I → P → Binary) (S : Finset I)
    (hu : nullity a S = 0) : Primitive a S := by
  intro C hC hn hz
  have hzC : C ∈ zeroSets a S := (mem_zeroSets a S C).mpr ⟨hC,hz⟩
  have hz0 : ∅ ∈ zeroSets a S :=
    (mem_zeroSets a S ∅).mpr ⟨Finset.empty_subset _,by simp [frequency]⟩
  have hc := Fintype.card_congr (retainedEquivZero a S)
  simp only [Fintype.card_coe] at hc
  change nullityCount a S = (zeroSets a S).card at hc
  rw [nullity_count,hu,pow_zero] at hc
  have he : zeroSets a S = ({∅} : Finset (Finset I)) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hx' := Finset.mem_singleton.mp hx
      simpa [hx'] using hz0
    · simpa using hc.ge
  rw [he,Finset.mem_singleton] at hzC
  exact (Finset.nonempty_iff_ne_empty.mp hn) hzC

theorem actual_projection_primitive (a : I → P → Binary) (d : ℕ)
    (p : Coeff I) (hp : Degree p d) :
    PrimitiveCoeffs a (filterProjection a d p) := by
  apply projection_primitive a (nullity a) (nullity_count a) (actual_nullity_drop a)
    (nullity_zero_primitive a) d p
  intro S hS
  exact hp S (lt_of_lt_of_le hS (nullity_le_card a S))

theorem actual_projection_idempotent (a : I → P → Binary) (d : ℕ)
    (p : Coeff I) (hp : Degree p d) :
    filterProjection a d (filterProjection a d p) = filterProjection a d p :=
  projection_fixed a d _ (actual_projection_primitive a d p hp)

end
end Nightfall.TC31
#print axioms Nightfall.TC31.nullity_count
#print axioms Nightfall.TC31.actual_nullity_drop
#print axioms Nightfall.TC31.actual_projection_primitive
#print axioms Nightfall.TC31.actual_projection_idempotent
