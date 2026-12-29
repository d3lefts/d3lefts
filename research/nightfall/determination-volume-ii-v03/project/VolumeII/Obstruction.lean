import VolumeII.Deadline
namespace VolumeII.Deadline
open Finset Parity
variable {w : Plan} {E : Wiring} {T : ℕ} {s : Mask}

def Normal (w : Plan) (s : Mask) := ∀ i ∈ s, (w i).card ≤ 2

theorem vanish (h : Fixed w E T) (e : Layout E) (z : Normal w s) (q : ℕ)
    (_d : q ≤ 79) (j : Branch) (b : q < 77+j.val) : ¬ reaches w E s q j := by
  rintro ⟨_,n⟩
  apply n
  apply sum_eq_zero
  intro i m
  unfold coeff
  split
  next a =>
    have l := simple h e i (z i m) _ a.2
    have p : (loc i).val ≤ 1 := by unfold loc;split <;> decide
    omega
  next => rfl

theorem row78 (h : Fixed w E T) (e : Layout E) (z : Normal w s)
    (a : ∑ i ∈ s, coeff w A 78 i = 0) (b : ∑ i ∈ s, coeff w B 77 i = 0)
    (j : Branch) : ¬ reaches w E s 78 j := by
  by_cases r : j.val ≤ 1
  · rcases (show ∀ k : Branch, k.val ≤ 1 → k = 0 ∨ k = 1 by decide) j r with rfl|rfl
    · exact fun u => u.2 (by rw [e.first];exact a)
    · exact fun u => u.2 (by rw [e.second];exact b)
  exact vanish h e z 78 (by decide) j (by omega)

theorem row79 (h : Fixed w E T) (e : Layout E) (z : Normal w s)
    (a : ∑ i ∈ s, coeff w A 79 i = 0) (b : ∑ i ∈ s, coeff w B 78 i = 0)
    (c : ∑ i ∈ s, coeff w B 77 i = 0)
    (j : Branch) : ¬ reaches w E s 79 j := by
  by_cases r : j.val ≤ 2
  · rcases (show ∀ k : Branch, k.val ≤ 2 → k = 0 ∨ k = 1 ∨ k = 2 by decide) j r with rfl|rfl|rfl
    · exact fun u => u.2 (by rw [e.first];exact a)
    · exact fun u => u.2 (by rw [e.second];exact b)
    · rintro ⟨_,n⟩
      apply n
      rw [e.third]
      change ∑ i ∈ s, coeff w C 77 i = 0
      rw [←c]
      apply sum_congr rfl
      intro i hi
      by_cases t : 77 ∈ w i
      · have l := simple h e i (z i hi) 77 t
        have eq : ∀ x : Label, 78 ≤ 77+(loc x).val → (x ∈ C ↔ x ∈ B) := by decide
        simp [coeff,eq _ l]
      · simp [coeff,t]
  exact vanish h e z 79 (by decide) j (by omega)

theorem simple_all (h : Fixed w E T) (e : Layout E) (m : paid w = 16) :
    ∀ s, Normal w s := by
  intro s i _
  have l := sum_le_sum (s:=univ.erase i) (fun a _ => (charge h e).2 a)
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at l
  have a := sum_erase_add univ (fun i => (w i).card) (mem_univ i)
  unfold paid at m
  omega

theorem one_exception (h : Fixed w E T) (e : Layout E) (m : paid w = 17) :
    ∃ x : Label, ∀ s, x ∉ s → Normal w s := by
  have u : ∃ i, 2 < (w i).card := by
    by_contra! l
    have c := sum_le_sum (s := univ) (fun i _ => l i)
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at c
    unfold paid at m
    omega
  obtain ⟨x,b⟩ := u
  refine ⟨x,?_⟩
  intro s n i a
  have ne : i ≠ x := fun eq => n (eq ▸ a)
  have mi : i ∈ univ.erase x := mem_erase.mpr ⟨ne,mem_univ i⟩
  have c := sum_le_sum (s:=(univ.erase x).erase i) (fun j _ => (charge h e).2 j)
  rw [sum_const,smul_eq_mul,card_erase_of_mem mi,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at c
  have g := sum_erase_add _ (fun j => (w j).card) mi
  have f := sum_erase_add _ (fun j => (w j).card) (mem_univ x)
  unfold paid at m
  omega

theorem theorem18_2_lower (h : Fixed w E T) (e : Layout E) :
    16 ≤ paid w ∧ 252 ≤ paid w + T := by
  have lo := (charge h e).1
  refine ⟨lo,?_⟩
  by_cases m : paid w = 16
  · obtain ⟨S,n,a,b,c,d⟩ := early (coeff w A 78) (coeff w B 77) (coeff w A 79) (coeff w B 78)
    have r := row_budget (h S n) 80 (by decide) (by
      intro q l k
      interval_cases q
      · exact row78 h e (simple_all h e m S) a b
      · exact row79 h e (simple_all h e m S) c d b)
    omega
  by_cases z : paid w = 17
  · obtain ⟨x,norm⟩ := one_exception h e z
    obtain ⟨S,n,v,a,b⟩ := early_disabled (coeff w A 78) (coeff w B 77) x
    have r := row_budget (h S n) 79 (by decide) (by
      intro q l k
      rw [show q=78 by omega]
      exact row78 h e (norm S v) a b)
    omega
  have a := passive_lower (h univ (by decide))
  omega

theorem actual_charge (h : Fixed w E T) (e : Layout E) (calls : ℕ) (b : paid w ≤ calls) :
    16 ≤ calls ∧ 252 ≤ calls+T := by
  obtain ⟨a,c⟩ := theorem18_2_lower h e
  omega
end VolumeII.Deadline
