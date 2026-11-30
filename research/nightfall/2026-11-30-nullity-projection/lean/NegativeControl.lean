import Ancillary

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators
noncomputable section
variable {L : ℕ}

def prependRow (b : Factor 2) (t : PureRow 2 L) : PureRow 2 (L+1) :=
  Fin.cons b t

theorem prependRow_head (b : Factor 2) (t : PureRow 2 L) :
    prependRow b t 0=b := rfl

theorem prependRow_tail (b : Factor 2) (t : PureRow 2 L) (j : Fin L) :
    prependRow b t j.succ=t j := rfl

theorem prependRow_injective (t : PureRow 2 L) :
    Function.Injective (fun b : Factor 2=>prependRow b t) := by
  intro b c h
  exact congrFun h 0

theorem prependRow_tail_eq {b c : Factor 2} {s t : PureRow 2 L}
    (h : prependRow b s=prependRow c t) : s=t := by
  funext j
  exact congrFun h j.succ

def zeroTriple (t : PureRow 2 L) : Finset (PureRow 2 (L+1)) :=
  univ.map ⟨fun b=>prependRow b t,prependRow_injective t⟩

theorem zeroTriple_card (t : PureRow 2 L) : (zeroTriple t).card=3 := by
  simp [zeroTriple,factor_card]

theorem factor_two_sum (j : Fin 2) :
    (∑ b : Factor 2,b.val j)=0 := by
  classical
  have h : (univ : Finset (Factor 2))=
      {firstAxis (by decide : 2≤2),secondAxis (by decide : 2≤2),combinedAxis (by decide : 2≤2)} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [factor_card,axis_ne,first_ne_combined,second_ne_combined]
  change (∑ b ∈ (univ : Finset (Factor 2)),b.val j)=0
  rw [h]
  rw [Finset.sum_insert,Finset.sum_pair]
  · fin_cases j <;> decide
  · exact second_ne_combined (by decide)
  · simp [axis_ne,first_ne_combined]

theorem zeroTriple_frequency (t : PureRow 2 L) :
    frequency (pureTensor (q:=2) (L:=L+1)) (zeroTriple t)=0 := by
  classical
  unfold frequency zeroTriple
  rw [Finset.sum_map]
  funext x
  simp only [Finset.sum_apply,Pi.zero_apply]
  simp only [pureTensor,prependRow,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [← Finset.sum_mul,factor_two_sum,zero_mul]

def fourSupport (t₀ t : PureRow 2 L) : Finset (PureRow 2 (L+1)) :=
  insert (prependRow (firstAxis (by decide)) t₀) (zeroTriple t)

theorem target_not_triple (t₀ t : PureRow 2 L) (h : t≠t₀) :
    prependRow (firstAxis (by decide)) t₀∉zeroTriple t := by
  intro hm
  obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hm
  exact h (prependRow_tail_eq hb)

theorem fourSupport_card (t₀ t : PureRow 2 L) (h : t≠t₀) :
    (fourSupport t₀ t).card=4 := by
  simp [fourSupport,Finset.card_insert_of_notMem (target_not_triple t₀ t h),zeroTriple_card]

theorem fourSupport_frequency (t₀ t : PureRow 2 L) (h : t≠t₀) :
    frequency (pureTensor (q:=2) (L:=L+1)) (fourSupport t₀ t)=
      pureTensor (prependRow (firstAxis (by decide)) t₀) := by
  unfold fourSupport frequency
  rw [Finset.sum_insert (target_not_triple t₀ t h)]
  change _+frequency pureTensor (zeroTriple t)=_
  rw [zeroTriple_frequency,add_zero]

theorem fourSupport_dependent (t₀ t : PureRow 2 L) :
    ¬primitive (pureTensor (q:=2) (L:=L+1)) (fourSupport t₀ t) := by
  intro h
  have hne : (zeroTriple t).Nonempty := Finset.card_pos.mp (by rw [zeroTriple_card]; decide)
  exact (primitive_iff_no_zero _ _).mp h _ (Finset.subset_insert _ _) hne
    (zeroTriple_frequency t)

/-- The introduction's negative control: a single frequency has at least
3^L-1 dependent supports of size four at tensor depth L+1.
This is a count of ALL supports, deliberately not a bound on K. -/
theorem dependent_four_fibers (t₀ : PureRow 2 L) :
    3^L-1 ≤
      ((univ : Finset (Finset (PureRow 2 (L+1)))).filter
        (fun S=>S.card=4 ∧ ¬primitive (pureTensor (q:=2) (L:=L+1)) S ∧
          frequency pureTensor S=pureTensor (prependRow (firstAxis (by decide)) t₀))).card := by
  classical
  let U := (univ : Finset (PureRow 2 L)).erase t₀
  have hcard : U.card=3^L-1 := by
    simp [U,Finset.card_erase_of_mem (Finset.mem_univ t₀),Fintype.card_fun,factor_card]
  rw [←hcard]
  apply Finset.card_le_card_of_injOn (fourSupport t₀)
  · intro t ht
    have hne := (Finset.mem_erase.mp ht).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fourSupport_card t₀ t hne,
      fourSupport_dependent t₀ t,fourSupport_frequency t₀ t hne⟩
  · intro s hs t ht he
    let b := firstAxis (by decide : 2≤2)
    have hmem : prependRow b s∈fourSupport t₀ s :=
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩)
    rw [he] at hmem
    rcases Finset.mem_insert.mp hmem with h|h
    · exact False.elim ((Finset.mem_erase.mp hs).1 (prependRow_tail_eq h))
    · obtain ⟨c,_,hc⟩ := Finset.mem_map.mp h
      exact (prependRow_tail_eq hc).symm

end
end Nightfall.BinaryCharacterV1
