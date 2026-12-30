import CountGoal

namespace VolumeII.FixedCount
open Finset Parity Deadline Arrival Packed

private theorem rows {w : Plan} {n : ℕ} (h : succeeds w n) :
    Fixed w Network.contacts n := fun s k => full_rows (h s k)

private theorem accounting {w : Plan} {n : ℕ} (h : succeeds w n) :
    paid w + (doubles w).card = 24 + excess w := by
  have e : (∑ i : Label, ((w i).card + (if (w i).card = 2 then 1 else 0))) =
      ∑ i : Label, (3 + ((w i).card - 3)) := by
    apply sum_congr rfl
    intro i _
    have := (charge (rows h) Network.layout).2 i
    split <;> omega
  rw [sum_add_distrib, sum_add_distrib] at e
  have ones : (∑ i : Label, if (w i).card = 2 then 1 else 0 : ℕ) =
      (doubles w).card := by
    unfold doubles
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [ones, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at e
  exact e

private theorem six {w : Plan} {n : ℕ} (h : succeeds w n)
    (c : 6 ≤ (doubles w).card) : 235 ≤ n := by
  obtain ⟨a,sub,size⟩ := exists_subset_card_eq c
  have two : aᶜ.card = 2 := by
    rw [card_compl, size, Fintype.card_fin]
  obtain ⟨x,y,_,eq⟩ := card_eq_two.mp two
  obtain ⟨s,k,p,q,u,v⟩ := early (coeff w A 78) (coeff w B 77)
    (fun i => if i = x then 1 else 0) (fun i => if i = y then 1 else 0)
  have norm : Normal w s := by
    intro i hi
    have ha : i ∈ a := by
      by_contra b
      have t : i ∈ aᶜ := mem_compl.mpr b
      rw [eq,mem_insert,mem_singleton] at t
      rcases t with rfl|rfl
      · simp [hi] at u
      · simp [hi] at v
    exact ((mem_filter.mp (sub ha)).2).le
  have f := rows h
  have r := row_budget (f s k) 79 (by decide) (by
    intro t l b
    rw [show t=78 by omega]
    exact row78 f Network.layout norm p q)
  omega

private theorem eight {w : Plan} {n : ℕ} (h : succeeds w n)
    (c : 8 ≤ (doubles w).card) : 236 ≤ n := by
  have all : doubles w = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,Fintype.card_fin]
    exact c)
  obtain ⟨s,k,a,b,d,e⟩ := early (coeff w A 78) (coeff w B 77) (coeff w A 79) (coeff w B 78)
  have norm : Normal w s := by
    intro i _
    have mem : i ∈ doubles w := by rw [all]; exact mem_univ _
    exact ((mem_filter.mp mem).2).le
  have f := rows h
  have r := row_budget (f s k) 80 (by decide) (by
    intro t l bnd
    interval_cases t
    · exact row78 f Network.layout norm a b
    · exact row79 f Network.layout norm d e b)
  omega

theorem count : countGoal := by
  intro w n h
  refine ⟨accounting h, six h, eight h, ?_⟩
  have bound := card_le_univ (doubles w)
  rw [Fintype.card_fin] at bound
  have := passive_lower (rows h univ (by decide))
  have a := accounting h
  by_cases c : 8 ≤ (doubles w).card
  · have := eight h c
    omega
  by_cases b : 6 ≤ (doubles w).card
  · have := six h b
    omega
  omega

private theorem limit {w : Plan} {n k : ℕ} (ex : Excluded n k)
    (law : legalPlan n w) (h : succeeds w n) : (doubles w).card < k := by
  by_contra! ge
  obtain ⟨s,sub,sz⟩ := exists_subset_card_eq ge
  exact ex w s sz sub law (fun r _ t => h r t)
    (fun r t => ⟨w,law,fun _ _ => rfl,h r t.ge⟩)

theorem transfer : transferGoal := by
  intro a b c d w n law h
  have bound := card_le_univ (doubles w)
  rw [Fintype.card_fin] at bound
  have lo := passive_lower (rows h univ (by decide))
  have lower : 230 + (doubles w).card ≤ n := by
    by_cases z : n = 234
    · subst n
      have := limit a law h
      omega
    by_cases z' : n = 235
    · subst n
      have := limit b law h
      omega
    by_cases z'' : n = 236
    · subst n
      have := limit c law h
      omega
    by_cases z''' : n = 237
    · subst n
      have := limit d law h
      omega
    omega
  have e := accounting h
  refine ⟨lower,by omega,?_⟩
  intro cap i
  have l := (charge (rows h) Network.layout).2 i
  have v : (w i).card - 3 ≤ excess w := by
    unfold excess
    have u := sum_erase_add univ (fun j : Label => (w j).card - 3) (mem_univ i)
    rw [← u]
    exact Nat.le_add_left _ _
  omega

end VolumeII.FixedCount
