import VolumeII.Notice
namespace VolumeII.Covering
open Finset

/-- A partial status transcript gives two disjoint subsets, good labels
and bad labels. Work with the membership promise of at least four survivors. -/
def settled (ok bad : S) (k : ℕ) :=
  ∃ R : S, R.card ≤ k ∧ ∀ s : S, ok ⊆ s → s ⊆ badᶜ → 4 ≤ s.card → 4 ≤ (s ∩ R).card

theorem terminal {ok bad : S} {k : ℕ} (hk : 4 ≤ k) (fit : ok ⊆ badᶜ) :
    settled ok bad k ↔ 4 ≤ ok.card ∨ 8 ≤ k+bad.card := by
  constructor
  · rintro ⟨R,sz,pass⟩
    by_contra! h
    have le : 4 ≤ (badᶜ : S).card := by
      rw [card_compl,Fintype.card_fin];omega
    have sub : badᶜ ⊆ R := by
      intro x hx
      obtain ⟨s,z,l,n⟩ := exists_subsuperset_card_eq (insert_subset hx fit)
        (show (insert x ok).card ≤ 4 by have := card_insert_le x ok;omega) le
      have a := pass s ((subset_insert _ _).trans z) l n.ge
      have e := eq_of_subset_of_card_le (inter_subset_left (s₁:=s) (s₂:=R)) (n.le.trans a)
      exact (mem_inter.mp (show x ∈ s ∩ R by rw [e];exact z (mem_insert_self ..))).2
    have c := card_le_card sub
    rw [card_compl,Fintype.card_fin] at c
    omega
  · rintro (h|h)
    · obtain ⟨R,g,e⟩ := exists_subset_card_eq h
      exact ⟨R,e.le.trans hk,fun s inc _ _ =>
        e.ge.trans (card_le_card (subset_inter (g.trans inc) Subset.rfl))⟩
    · exact ⟨badᶜ,by rw [card_compl,Fintype.card_fin];omega,fun s _ inc n =>
        n.trans (card_le_card (subset_inter Subset.rfl inc))⟩

/-- Any order of distinct inspections can be answered by three positives
and 7-k negatives. Every further reply ends the unresolved region. -/
theorem query_price (k : ℕ) (lo : 4 ≤ k) (hi : k < 8) :
    (∀ ok bad : S, ok ⊆ badᶜ → 11-k ≤ ok.card+bad.card → settled ok bad k) ∧
    (∀ asked : S, asked.card = 10-k → ∃ ok bad : S,
       ok ∪ bad = asked ∧ ok ⊆ badᶜ ∧ ¬ settled ok bad k) := by
  constructor
  · intro ok bad fit len
    rw [terminal lo fit]
    omega
  · intro q len
    obtain ⟨ok,sub,e⟩ := exists_subset_card_eq (show 3 ≤ q.card by omega)
    have t : ok ⊆ (q \ ok)ᶜ := fun i m => mem_compl.mpr (fun b => (mem_sdiff.mp b).2 m)
    refine ⟨ok,q \ ok,by rw [union_comm,sdiff_union_of_subset sub],t,?_⟩
    rw [terminal lo t,card_sdiff_of_subset sub]
    omega

def delayed (b : ℕ) := 8+4*(b/8)+min 4 (b%8)

theorem worst_prefix (w : P → ℕ) (b : ℕ) (budget : ∑ i, w i = b) :
    ∃ F : S, F.card = 4 ∧ delayed b ≤ 8+∑ i ∈ F, w i := by
  let H := univ.filter (fun i => b/8 < w i)
  by_cases h : 4 ≤ H.card
  · obtain ⟨F,inc,e⟩ := exists_subset_card_eq h
    have d := sum_le_sum (s:=F) (f:=fun _ => b/8+1) (g:=w)
      (fun i m => (mem_filter.mp (inc m)).2)
    rw [sum_const,smul_eq_mul,e] at d
    exact ⟨F,e,by unfold delayed;omega⟩
  · obtain ⟨F,inc,e⟩ := exists_superset_card_eq (le_of_not_ge h) (by decide)
    have u : ∀ i ∈ univ \ F, w i ≤ b/8 := by
      intro i m
      by_contra! n
      exact (mem_sdiff.mp m).2 (inc (mem_filter.mpr ⟨mem_univ _,n⟩))
    have c := sum_le_card_nsmul _ _ _ u
    rw [smul_eq_mul,card_sdiff_of_subset (subset_univ _),e,card_univ,Fintype.card_fin] at c
    have g := sum_sdiff (f:=w) (subset_univ F)
    rw [budget] at g
    refine ⟨F,e,?_⟩
    unfold delayed
    change (∑ i ∈ univ \ F, w i) ≤ 4 * (b / 8) at c
    omega

theorem balanced_prefix (b : ℕ) (l : b ≤ 16) :
    ∃ w : P → ℕ, (∑ i, w i) = b ∧ (∀ i, w i ≤ 2) ∧
      ∀ F : S, F.card = 4 → 8+∑ i ∈ F, w i ≤ delayed b := by
  obtain ⟨R,_,e⟩ := exists_subset_card_eq (s:=(univ:S))
    (show b%8 ≤ (univ:S).card by rw [card_univ,Fintype.card_fin];omega)
  refine ⟨fun i => b/8 + if i ∈ R then 1 else 0,?_,?_,?_⟩
  · rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_boole]
    simp [e];omega
  · intro i
    dsimp only
    split
    next m => have := card_pos.mpr (show R.Nonempty from ⟨i,m⟩);omega
    next => omega
  · intro F f
    rw [sum_add_distrib,sum_const,smul_eq_mul,f,sum_boole,filter_mem_eq_inter]
    have u := card_le_card (inter_subset_left (s₁:=F) (s₂:=R))
    have v := card_le_card (inter_subset_right (s₁:=F) (s₂:=R))
    unfold delayed
    simp only [Nat.cast_id]
    omega

theorem late_notice (b : ℕ) (l : b ≤ 16) :
    IsLeast {v : ℕ | ∃ w : P → ℕ, (∑ i, w i) = b ∧
       ∀ F : S, F.card = 4 → 8 + ∑ i ∈ F, w i ≤ v} (delayed b) := by
  obtain ⟨w,e,_,f⟩ := balanced_prefix b l
  refine ⟨⟨w,e,f⟩,?_⟩
  rintro v ⟨u,n,h⟩
  obtain ⟨F,k,d⟩ := worst_prefix u b n
  exact d.trans (h F k)
end VolumeII.Covering
