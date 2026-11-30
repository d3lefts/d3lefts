import RootBridge
import ActualFiber

namespace Nightfall.BinaryCharacterV1
open Finset
open Nightfall.TensorCharacterV12.Wave4
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem primitive_iff_no_zero (a : I → V) (S : Finset I) :
    primitive a S ↔ ∀ T : Finset I, T ⊆ S → T.Nonempty → frequency a T ≠ 0 := by
  classical
  constructor
  · intro hp T hT hn hz
    have hs : S \ T ∈ retained a S := by
      apply (mem_retained a S _).2
      refine ⟨Finset.sdiff_subset,?_⟩
      have h := Finset.sum_sdiff (f:=a) hT
      change frequency a (S\T)+frequency a T=frequency a S at h
      simpa [hz] using h
    rw [retained_primitive a S hp, Finset.mem_singleton] at hs
    obtain ⟨i,hi⟩ := hn
    have hi' : i ∈ S \ T := hs.symm ▸ hT hi
    exact (Finset.mem_sdiff.mp hi').2 hi
  · intro h
    by_contra hp
    have hn : 0 < nullity a S := Nat.pos_of_ne_zero hp
    have hm : 1 < (retained a S).card := by
      change 1 < multiplicity a S
      rw [multiplicity_pow]
      exact Nat.one_lt_pow (by decide) (by omega)
    have hex : ∃ R ∈ retained a S, R ≠ S := by
      by_contra! h'
      have hsub : retained a S ⊆ {S} := fun R hR => Finset.mem_singleton.mpr (h' R hR)
      have hc := Finset.card_le_card hsub
      simp at hc
      omega
    obtain ⟨R,hR,hne⟩ := hex
    obtain ⟨hRS,hf⟩ := (mem_retained a S R).mp hR
    have hdiff : (S\R).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      have hSR : S ⊆ R := Finset.sdiff_eq_empty_iff_subset.mp he
      exact hne (Finset.Subset.antisymm hRS hSR)
    exact h (S\R) Finset.sdiff_subset hdiff ((frequency_sdiff a S R hRS).mpr hf)

theorem primitive_iff_independent (a : I → V) (S : Finset I) :
    primitive a S ↔ LinearIndependent (ZMod 2) (fun i : S => a i.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hp c hc i
    have hz : frequency a (bitSupport S c)=0 := by
      rw [labelMap_bitSupport]
      exact hc
    have he : bitSupport S c=∅ := by
      by_contra hn
      exact (primitive_iff_no_zero a S).mp hp _ (bitSupport_subset S c)
        (Finset.nonempty_iff_ne_empty.mpr hn) hz
    have hc' := congrFun (indicator_bitSupport S c) i
    rw [he] at hc'
    simpa [indicator] using hc'.symm
  · intro hi
    apply (primitive_iff_no_zero a S).mpr
    intro T hT hn hz
    have hc : labelMap a S (indicator S T)=0 := by rw [labelMap_indicator a S T hT,hz]
    have h := hi (indicator S T) hc
    obtain ⟨i,hiT⟩ := hn
    have h' := h ⟨i,hT hiT⟩
    simp [indicator,hiT] at h'

variable {q L : ℕ}

/-- Product over the already processed sites, on the common full
coordinate domain. This permits arbitrary site order without changing
the tensor representation or requiring transports between dependent types. -/
def partialTensor (rows : I → PureRow q L) (S : Finset (Fin L)) (i : I)
    (x : Fin L → Fin q) : F2 :=
  ∏ j ∈ S,(rows i j).val (x j)

theorem partialTensor_univ (rows : I → PureRow q L) :
    partialTensor rows univ = fun i => pureTensor (rows i) := rfl

theorem partialTensor_update (rows : I → PureRow q L) (S : Finset (Fin L))
    (j : Fin L) (hj : j ∉ S) (i : I) (x : Fin L → Fin q) (y : Fin q) :
    partialTensor rows S i (Function.update x j y) = partialTensor rows S i x := by
  unfold partialTensor
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (show k ≠ j from fun e => hj (e ▸ hk))]

theorem partialTensor_insert (rows : I → PureRow q L) (S : Finset (Fin L))
    (j : Fin L) (hj : j ∉ S) (i : I) (x : Fin L → Fin q) :
    partialTensor rows (insert j S) i x =
      partialTensor rows S i x * (rows i j).val (x j) := by
  simp [partialTensor,Finset.prod_insert hj,mul_comm]

/-- Pullback by a map of coordinate domains cannot increase row rank.
If both maps exist on a row family, their ranks agree. -/
def pullback {X Y : Type*} (f : Y → X) : (X → F2) →ₗ[F2] (Y → F2) where
  toFun p := p ∘ f
  map_add' p g := rfl
  map_smul' c p := rfl

theorem rowRank_pullback_le {X Y : Type*} [Fintype X] [Fintype Y]
    (p : I → X → F2) (f : Y → X) :
    rowRank (fun i => p i ∘ f) ≤ rowRank p := by
  classical
  have hspan :
      (Submodule.span F2 (Set.range p)).map (pullback f) =
        Submodule.span F2 (Set.range (fun i => p i ∘ f)) := by
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨p i,⟨i,rfl⟩,rfl⟩
  unfold rowRank
  rw [← hspan]
  exact Submodule.finrank_map_le _ _

theorem appended_pullback (rows : I → PureRow q L) (S : Finset (Fin L))
    (j : Fin L) (hj : j ∉ S) (i : I) (x : Fin L → Fin q) (y : Fin q) :
    tens (partialTensor rows S) (fun i => (rows i j).val) i (x,y) =
      partialTensor rows (insert j S) i (Function.update x j y) := by
  rw [partialTensor_insert rows S j hj,partialTensor_update rows S j hj]
  simp [tens]

theorem rank_insert_eq (rows : I → PureRow q L) (S : Finset (Fin L))
    (j : Fin L) (hj : j ∉ S) :
    rowRank (partialTensor rows (insert j S)) =
      rowRank (tens (partialTensor rows S) (fun i => (rows i j).val)) := by
  classical
  apply le_antisymm
  · have h := rowRank_pullback_le
      (tens (partialTensor rows S) (fun i => (rows i j).val))
      (fun x : Fin L → Fin q => (x,x j))
    convert h using 2
    funext i x
    simp [Function.comp_def,tens,partialTensor_insert rows S j hj]
  · have h := rowRank_pullback_le (partialTensor rows (insert j S))
      (fun z : (Fin L → Fin q) × Fin q => Function.update z.1 j z.2)
    convert h using 2
    funext i z
    exact appended_pullback rows S j hj i z.1 z.2

theorem partialRank_insert_mono (rows : I → PureRow q L)
    (S : Finset (Fin L)) (j : Fin L) (hj : j ∉ S) :
    rowRank (partialTensor rows S) ≤ rowRank (partialTensor rows (insert j S)) := by
  rw [rank_insert_eq rows S j hj]
  exact tensor_rank_mono _ _ (fun i => (rows i j).property)

/-- Relation splitting is preserved by the actual append operation.
The two pullbacks above give both directions of the relation identity. -/
theorem partialSplit_insert (rows : I → PureRow q L)
    (S : Finset (Fin L)) (j : Fin L) (hj : j ∉ S)
    (A : Finset I) (hs : Splits (partialTensor rows S) A) :
    Splits (partialTensor rows (insert j S)) A := by
  intro c hc x
  have hnew := splits_extend (partialTensor rows S) (fun i => (rows i j).val) A hs
  have hz (z : (Fin L → Fin q) × Fin q) :
      ∑ i, c i * tens (partialTensor rows S) (fun i => (rows i j).val) i z=0 := by
    simp_rw [appended_pullback rows S j hj]
    exact hc _
  have h := hnew c hz (x,x j)
  simpa [tens,partialTensor_insert rows S j hj] using h

theorem partialSplit_extend (rows : I → PureRow q L)
    (S T : Finset (Fin L)) (A : Finset I)
    (hs : Splits (partialTensor rows S) A) :
    Splits (partialTensor rows (T ∪ S)) A := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hs
  | @insert j T hj ih =>
    rw [Finset.insert_union]
    by_cases h : j ∈ T ∪ S
    · rw [Finset.insert_eq_of_mem h]; exact ih
    · exact partialSplit_insert rows (T ∪ S) j h A ih

theorem partialRank_strict (rows : I → PureRow q L)
    (hcon : Connected (fun i => pureTensor (rows i)))
    (S : Finset (Fin L)) (j : Fin L) (hj : j ∉ S)
    (hv : ∃ i k, rows i j ≠ rows k j) :
    rowRank (partialTensor rows S) < rowRank (partialTensor rows (insert j S)) := by
  classical
  by_contra! h
  have he : rowRank (tens (partialTensor rows S) (fun i => (rows i j).val)) =
      rowRank (partialTensor rows S) := by
    rw [← rank_insert_eq rows S j hj]
    exact le_antisymm h (partialRank_insert_mono rows S j hj)
  obtain ⟨i,k,hik⟩ := hv
  let A : Finset I := univ.filter (fun l => (rows l j).val=(rows i j).val)
  have hs : Splits (partialTensor rows S) A :=
    rank_equal_splits _ _ (fun l => (rows l j).property) he (rows i j).val
  have hfull := partialSplit_extend rows S univ A hs
  rw [Finset.univ_union,partialTensor_univ] at hfull
  apply hcon A ⟨i,by simp [A]⟩ _ hfull
  intro hA
  have hk : k ∈ A := hA.symm ▸ Finset.mem_univ k
  exact hik (Subtype.ext ((Finset.mem_filter.mp hk).2.symm))

/-- Any collection of varying sites not in S costs one rank unit per site.
The full family is connected, but the intermediate prefix need not be. -/
theorem partialRank_charge (rows : I → PureRow q L)
    (hcon : Connected (fun i => pureTensor (rows i)))
    (S T : Finset (Fin L)) (hdis : Disjoint T S) :
    ((T.filter (fun j => ∃ i k,rows i j ≠ rows k j)).card) +
      rowRank (partialTensor rows S) ≤ rowRank (partialTensor rows (T ∪ S)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa
  | @insert j T hj ih =>
    have hd := Finset.disjoint_insert_left.mp hdis
    have hprev := ih hd.2
    have hn : j ∉ T ∪ S := by simp [hj,hd.1]
    rw [Finset.insert_union,Finset.filter_insert]
    split
    · rename_i hv
      rw [Finset.card_insert_of_notMem (by simp [hj])]
      have hinc := partialRank_strict rows hcon (T ∪ S) j hn hv
      omega
    · have hinc := partialRank_insert_mono rows (T ∪ S) j hn
      omega

theorem partialRank_complement (rows : I → PureRow q L)
    (hcon : Connected (fun i => pureTensor (rows i))) (S : Finset (Fin L)) :
    ((univ \ S).filter (fun j => ∃ i k, rows i j ≠ rows k j)).card +
      rowRank (partialTensor rows S) ≤ rowRank (fun i => pureTensor (rows i)) := by
  have h := partialRank_charge rows hcon S (univ \ S) Finset.sdiff_disjoint
  have hu : (univ \ S) ∪ S = (univ : Finset (Fin L)) := by
    ext j; simp
  rwa [hu,partialTensor_univ] at h

end
end Nightfall.BinaryCharacterV1
