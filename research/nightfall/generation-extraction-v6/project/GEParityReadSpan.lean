import GEParityPath

/-! Original-read spans and the additive rank ball are exactly equivalent
over F₂. This is the classical parity-length bridge and the inclusion
of every q-read subspace in the q-query frequency ball. -/
namespace Nightfall.GEv6.ParityPath
open Finset
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype V] [DecidableEq V]

def binaryCoefficientSpan (J : Finset V) : Submodule (ZMod 2) V where
  carrier := {u | ∃ c : V → ZMod 2, (∑ j ∈ J, c j • j) = u}
  zero_mem' := ⟨fun _ => 0,by simp⟩
  add_mem' := by
    rintro u v ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨fun j => c j+d j,?_⟩
    simp only [add_smul,Finset.sum_add_distrib,hc,hd]
  smul_mem' := by
    rintro a u ⟨c,hc⟩
    refine ⟨fun j => a*c j,?_⟩
    simp only [mul_smul,← Finset.smul_sum,hc]

theorem span_le_binary_coefficients (J : Finset V) :
    Submodule.span (ZMod 2) (J : Set V) ≤ binaryCoefficientSpan J := by
  apply Submodule.span_le.mpr
  intro x hx
  change x ∈ J at hx
  change ∃ c : V → ZMod 2, (∑ j ∈ J,c j • j)=x
  refine ⟨fun j => if j=x then 1 else 0,?_⟩
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ h
    simp [h]
  · intro h
    exact False.elim (h hx)

theorem binary_coefficient_subset_sum (J : Finset V) (c : V → ZMod 2) :
    (∑ j ∈ J,c j • j) = ∑ j ∈ J.filter (fun x => c x=1), j := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  have h : c j=0 ∨ c j=1 := by
    generalize c j = b
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with h | h <;> simp [h]

theorem finset_sum_in_word_ball (R S : Finset V) (hS : S ⊆ R) :
    WordBall R S.card (∑ j ∈ S,j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp,by simp⟩
  | @insert a S ha ih =>
    have hs : S ⊆ R := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have hRa : a ∈ R := hS (Finset.mem_insert_self a S)
    obtain ⟨l,hl,hr,he⟩ := ih hs
    refine ⟨a::l,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem ha,List.length_cons]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with hh | hh
      · simpa [hh] using hRa
      · exact hr x hh
    · rw [List.sum_cons,he,Finset.sum_insert ha]

theorem read_span_in_word_ball (R J : Finset V) (q : ℕ)
    (hJ : J ⊆ R) (hc : J.card ≤ q) (u : V)
    (hu : u ∈ Submodule.span (ZMod 2) (J : Set V)) :
    WordBall R q u := by
  obtain ⟨c,hc'⟩ := span_le_binary_coefficients J hu
  let S := J.filter (fun x => c x=1)
  have hS : S ⊆ J := Finset.filter_subset _ _
  have he : (∑ j ∈ S,j) = u := (binary_coefficient_subset_sum J c).symm.trans hc'
  have hword := finset_sum_in_word_ball R S (hS.trans hJ)
  rw [he] at hword
  exact word_ball_mono R S.card q ((Finset.card_le_card hS).trans hc) u hword

theorem list_sum_in_read_span (J : Finset V) (l : List V)
    (hl : ∀ x ∈ l,x ∈ J) :
    l.sum ∈ Submodule.span (ZMod 2) (J : Set V) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    apply Submodule.add_mem
    · exact Submodule.subset_span (hl a (by simp))
    · exact ih (fun x hx => hl x (by simp [hx]))

theorem word_ball_iff_read_span (R : Finset V) (q : ℕ) (u : V) :
    WordBall R q u ↔ ∃ J : Finset V, J ⊆ R ∧ J.card ≤ q ∧
      u ∈ Submodule.span (ZMod 2) (J : Set V) := by
  constructor
  · rintro ⟨l,hl,hr,he⟩
    refine ⟨l.toFinset,?_,?_,?_⟩
    · intro x hx
      exact hr x (List.mem_toFinset.mp hx)
    · exact (List.toFinset_card_le l).trans hl
    · rw [← he]
      exact list_sum_in_read_span l.toFinset l (fun x hx => List.mem_toFinset.mpr hx)
  · rintro ⟨J,hJ,hc,hu⟩
    exact read_span_in_word_ball R J q hJ hc u hu

theorem shortest_parity_read_span (R : Finset V) (u : V)
    (h : ∃ q,WordBall R q u) (q : ℕ) :
    (∃ J : Finset V, J ⊆ R ∧ J.card ≤ q ∧
      u ∈ Submodule.span (ZMod 2) (J : Set V)) ↔ parityLength R u h ≤ q := by
  rw [← word_ball_iff_read_span,parity_length_iff R u h]

end Nightfall.GEv6.ParityPath
