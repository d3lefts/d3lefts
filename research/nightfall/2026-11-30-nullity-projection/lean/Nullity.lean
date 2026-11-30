import Statements

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem mem_retained (a : I → V) (S R : Finset I) :
    R ∈ retained a S ↔ R ⊆ S ∧ frequency a R = frequency a S := by
  simp [retained]

theorem self_retained (a : I → V) (S : Finset I) : S ∈ retained a S :=
  (mem_retained a S S).2 ⟨Subset.rfl, rfl⟩

def indicator (S R : Finset I) : S → ZMod 2 :=
  fun i => if i.val ∈ R then 1 else 0

def bitSupport (S : Finset I) (b : S → ZMod 2) : Finset I :=
  S.filter (fun i => if h : i ∈ S then b ⟨i,h⟩ = 1 else False)

theorem bitSupport_subset (S : Finset I) (b : S → ZMod 2) :
    bitSupport S b ⊆ S := filter_subset _ _

theorem indicator_bitSupport (S : Finset I) (b : S → ZMod 2) :
    indicator S (bitSupport S b) = b := by
  funext i
  rcases bit_cases (b i) with h | h <;>
    simp [indicator, bitSupport, i.property, h]

theorem bitSupport_indicator (S R : Finset I) (hR : R ⊆ S) :
    bitSupport S (indicator S R) = R := by
  ext i
  by_cases hi : i ∈ S
  · simp [bitSupport, hi, indicator]
  · have hr : i ∉ R := fun h => hi (hR h)
    simp [bitSupport, hi, hr]

theorem labelMap_indicator (a : I → V) (S R : Finset I) (hR : R ⊆ S) :
    labelMap a S (indicator S R) = frequency a R := by
  classical
  change (∑ i : S, (if i.val ∈ R then (1 : ZMod 2) else 0) • a i.val) =
    ∑ i ∈ R, a i
  simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi; exact (Finset.mem_filter.mp hi).2
  · intro i hi j hj he; exact Subtype.ext he
  · intro j hj
    exact ⟨⟨j,hR hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩, rfl⟩
  · intro i hi; rfl

theorem labelMap_bitSupport (a : I → V) (S : Finset I) (b : S → ZMod 2) :
    frequency a (bitSupport S b) = labelMap a S b := by
  rw [← labelMap_indicator a S _ (bitSupport_subset S b), indicator_bitSupport]

/-- The retained support fiber is exactly a translate of the actual binary
linear-map kernel. This gives equation (Aaction)'s cardinal, not a supplied
rank or cardinality premise. -/
def retainedEquivKernel (a : I → V) (S : Finset I) :
    (retained a S : Type _) ≃ LinearMap.ker (labelMap a S) where
  toFun R := ⟨indicator S R.val - indicator S S, by
    have h := (mem_retained a S R.val).1 R.property
    rw [LinearMap.mem_ker, map_sub, labelMap_indicator a S R.val h.1,
      labelMap_indicator a S S (Subset.rfl), h.2, sub_self]⟩
  invFun v := ⟨bitSupport S (v.val + indicator S S), by
    apply (mem_retained a S _).2
    refine ⟨bitSupport_subset _ _, ?_⟩
    rw [labelMap_bitSupport, map_add, labelMap_indicator a S S (Subset.rfl)]
    have hv : labelMap a S v.val = 0 := LinearMap.mem_ker.mp v.property
    rw [hv, zero_add]⟩
  left_inv R := by
    apply Subtype.ext
    change bitSupport S (indicator S R.val - indicator S S + indicator S S) = R.val
    rw [sub_add_cancel]
    exact bitSupport_indicator S R.val ((mem_retained a S R.val).1 R.property).1
  right_inv v := by
    apply Subtype.ext
    change indicator S (bitSupport S (v.val + indicator S S)) - indicator S S = v.val
    rw [indicator_bitSupport, add_sub_cancel_right]

theorem multiplicity_pow (a : I → V) (S : Finset I) :
    multiplicity a S = 2 ^ nullity a S := by
  classical
  letI : Fintype (LinearMap.ker (labelMap a S)) := Fintype.ofFinite _
  calc
    multiplicity a S = Fintype.card (retained a S : Type _) := by simp [multiplicity]
    _ = Fintype.card (LinearMap.ker (labelMap a S)) :=
      Fintype.card_congr (retainedEquivKernel a S)
    _ = 2 ^ nullity a S := by rw [Module.card_eq_pow_finrank (K := ZMod 2)]; simp [nullity]

theorem nullity_le_card (a : I → V) (S : Finset I) : nullity a S ≤ S.card := by
  have h := (labelMap a S).finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_coe] at h
  unfold nullity
  omega

theorem retained_subset_of_retained (a : I → V) (S R : Finset I)
    (h : R ∈ retained a S) : retained a R ⊆ retained a S := by
  intro U hU
  obtain ⟨hRS,hf⟩ := (mem_retained a S R).1 h
  obtain ⟨hUR,hg⟩ := (mem_retained a R U).1 hU
  exact (mem_retained a S U).2 ⟨hUR.trans hRS,hg.trans hf⟩

theorem multiplicity_strict (a : I → V) (S R : Finset I)
    (h : R ∈ retained a S) (hne : R ≠ S) :
    multiplicity a R < multiplicity a S := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨retained_subset_of_retained a S R h, ?_⟩
  intro he
  have hs : S ∈ retained a R := he.symm ▸ self_retained a S
  have hSR := ((mem_retained a R S).1 hs).1
  exact hne (Finset.Subset.antisymm ((mem_retained a S R).1 h).1 hSR)

theorem nullity_strict (a : I → V) (S R : Finset I)
    (h : R ∈ retained a S) (hne : R ≠ S) : nullity a R < nullity a S := by
  have hc := multiplicity_strict a S R h hne
  rw [multiplicity_pow, multiplicity_pow] at hc
  by_contra! hn
  have hp : 2 ^ nullity a S ≤ 2 ^ nullity a R := Nat.pow_le_pow_right (by decide) hn
  omega

theorem retained_primitive (a : I → V) (S : Finset I) (h : primitive a S) :
    retained a S = {S} := by
  have hc : (retained a S).card = 1 := by
    change multiplicity a S = 1
    rw [multiplicity_pow, show nullity a S = 0 from h, pow_zero]
  obtain ⟨R,hR⟩ := Finset.card_eq_one.mp hc
  have hm := self_retained a S
  rw [hR, Finset.mem_singleton] at hm
  simpa [hm] using hR

/-- Source rank-nullity in the exact finite label-map model. The range
equals the span of the indexed labels (the next lemma). -/
theorem rank_nullity (a : I → V) (S : Finset I) :
    Module.finrank (ZMod 2) (LinearMap.range (labelMap a S)) + nullity a S = S.card := by
  simpa [nullity, Module.finrank_pi] using (labelMap a S).finrank_range_add_finrank_ker

theorem labelMap_range (a : I → V) (S : Finset I) :
    LinearMap.range (labelMap a S) =
      Submodule.span (ZMod 2) (Set.range (fun i : S => a i.val)) := by
  classical
  apply le_antisymm
  · intro v hv
    obtain ⟨b,rfl⟩ := hv
    change (∑ i : S, b i • a i.val) ∈ _
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨i,rfl⟩ := hv
    refine ⟨indicator S {i.val}, ?_⟩
    rw [labelMap_indicator a S {i.val} (by simpa using i.property)]
    simp [frequency]

theorem nullity_eq_card_sub_rank (a : I → V) (S : Finset I) :
    nullity a S = S.card -
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (fun i : S => a i.val))) := by
  have h := rank_nullity a S
  rw [labelMap_range] at h
  omega

end
end Nightfall.BinaryCharacterV1
