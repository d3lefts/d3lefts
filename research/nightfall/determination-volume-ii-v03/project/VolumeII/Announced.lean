import VolumeII.Reduction
namespace VolumeII.Arrival
open Finset Deadline Parity

theorem needs_two {n : ℕ} {s : Mask} {w : Plan} (h : FitsRows w Network.contacts n s)
    (i : Label) (p : Branch) (alone : ∀ k ∈ s, k ∈ Network.contacts p → k = i) :
    2 ≤ (w i).card := by
  obtain ⟨K,inj,dep⟩ := h
  let seed : Trit × Trit → Input := fun v j => if j = p then v else (0,0)
  let read : Trit × Trit → (w i → Trit) := fun v t => K (seed v) (t.val+(p).val)
  have g : Function.Injective read := by
    intro x y eq
    have f : seed x = seed y := by
      apply inj
      intro q hq
      by_cases use : q-(p).val ∈ w i ∧ (p).val ≤ q
      · have c := congrFun eq ⟨q-(p).val,use.1⟩
        simpa [read,Nat.sub_add_cancel use.2] using c
      · apply dep
        intro j a
        by_cases jx : j = p
        · subst j
          obtain ⟨jq,nonzero⟩ := a
          have tick : q-(p).val ∈ w i := by
            by_contra n
            apply nonzero
            apply sum_eq_zero
            intro k mk
            unfold coeff
            split
            next a => exact (n ((alone k mk a.1) ▸ a.2)).elim
            next => rfl
          exact (use ⟨tick,jq⟩).elim
        · simp [seed,jx]
    simpa [seed] using congrFun f (p)
  have b := Fintype.card_le_of_injective _ g
  simp only [Trit,Fintype.card_fun,Fintype.card_prod,ZMod.card,Fintype.card_coe] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp b

theorem announced_deadline {n calls : ℕ} {w : Plan} {s : Mask} (four : s.card = 4)
    (budget : paid w ≤ calls) (recover : lossless (mask w s) n) :
    8 ≤ calls ∧ 234 ≤ n ∧ 242 ≤ calls+n := by
  have fits := full_rows recover
  have time := passive_lower fits
  have per (i) (m : i ∈ s) : 2 ≤ (w i).card := by
    have c : (insert i sᶜ).card = 5 := by
      rw [card_insert_of_notMem (by simpa),card_compl,four];rfl
    obtain ⟨p,eq⟩ := Network.all_five _ (mem_powersetCard.mpr ⟨subset_univ _,c⟩)
    apply needs_two fits i p
    intro k mk e
    rw [eq] at e
    exact (mem_insert.mp e).resolve_right (by simpa)
  have l := sum_le_sum per
  rw [sum_const,smul_eq_mul,four] at l
  have z : 4*2 ≤ calls := l.trans ((sum_le_sum_of_subset (subset_univ _)).trans budget)
  omega
end VolumeII.Arrival
