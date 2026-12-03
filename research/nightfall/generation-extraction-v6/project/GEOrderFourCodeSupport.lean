import GEOrderFourCodePush

/-! All four tensor axes matter: the 16 basis coordinates determine
every other coordinate by a decreasing ternary-digit recurrence. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.Route1Polylog

def orderFourDigit (i : OrderFourCoord) (a : Fin 4) : ℕ :=
  i.val / 3^a.val % 3

def orderFourLower (i : OrderFourCoord) (a : Fin 4) (c : ℕ) : OrderFourCoord :=
  ⟨i.val - c * 3^a.val, (Nat.sub_le _ _).trans_lt i.isLt⟩

def orderFourBasisIndex (i : OrderFourCoord) : Fin 16 :=
  ⟨orderFourDigit i 0 % 2 + 2*(orderFourDigit i 1 % 2) +
    4*(orderFourDigit i 2 % 2) + 8*(orderFourDigit i 3 % 2), by omega⟩

theorem orderFour_nondouble_is_basis (i : OrderFourCoord)
    (h : ∀ a : Fin 4, orderFourDigit i a ≠ 2) :
    orderFourBasisCoord (orderFourBasisIndex i) = i := by
  revert h
  fin_cases i <;> decide

theorem orderFour_lower_lt (i : OrderFourCoord) (a : Fin 4) (c : ℕ)
    (hc : 0 < c) (hd : orderFourDigit i a = 2) :
    (orderFourLower i a c).val < i.val := by
  have hi : 0 < i.val := by
    by_contra! h
    have h0 : i.val = 0 := by omega
    simp [orderFourDigit, h0] at hd
  exact Nat.sub_lt hi (Nat.mul_pos hc (by positivity))

set_option maxHeartbeats 0 in
theorem orderFour_axis_row (i : OrderFourCoord) (a : Fin 4)
    (hd : orderFourDigit i a = 2) :
    orderFourRow i =
      orderFourRow (orderFourLower i a 1) ^^^ orderFourRow (orderFourLower i a 2) := by
  revert hd
  fin_cases a <;> fin_cases i <;> decide

theorem orderFour_axis_codeword (x : Mask16) (i : OrderFourCoord) (a : Fin 4)
    (hd : orderFourDigit i a = 2) :
    orderFourCodeword x i =
      (orderFourCodeword x (orderFourLower i a 1) ^^
        orderFourCodeword x (orderFourLower i a 2)) := by
  apply maskBit_injective
  unfold orderFourCodeword
  rw [maskBit_xor, ← maskDot_eq_parity, ← maskDot_eq_parity, ← maskDot_eq_parity,
    ← maskDot_xor_left, orderFour_axis_row i a hd]

theorem orderFour_basis_bits_surjective :
    Function.Surjective (fun x : Mask16 => fun i : Fin 16 => x.getLsbD i.val) := by
  classical
  let f : Mask16 → Fin 16 → Bool := fun x i => x.getLsbD i.val
  have hf : Function.Injective f := by
    intro x y h
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    exact congrFun h ⟨i, hi⟩
  have hc : (univ.image f).card = 65536 := by
    rw [Finset.card_image_of_injective univ hf, Finset.card_univ, mask16_card]
  have hu : (univ : Finset (Fin 16 → Bool)).card = 65536 := by
    simp [Fintype.card_fun] <;> norm_num
  have he : univ.image f = (univ : Finset (Fin 16 → Bool)) :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hc,hu])
  intro w
  have hm : w ∈ univ.image f := by rw [he]; exact mem_univ w
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
  exact ⟨x, hx⟩

private theorem even_triplet_first (a b c : Bool)
    (h : ((a ^^ b) ^^ c) = false) : a = (b ^^ c) := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

/-- The parity equations for the digit-2 positions characterize the
actual 81-coordinate code, not just a larger single-axis support. -/
theorem orderFour_range_of_all_axis_even (w : OrderFourCoord → Bool)
    (heven : ∀ i a, orderFourDigit i a = 2 →
      ((w i ^^ w (orderFourLower i a 1)) ^^ w (orderFourLower i a 2)) = false) :
    w ∈ Set.range orderFourCodeword := by
  obtain ⟨x, hx⟩ := orderFour_basis_bits_surjective (fun j => w (orderFourBasisCoord j))
  have hb (j : Fin 16) :
      orderFourCodeword x (orderFourBasisCoord j) = w (orderFourBasisCoord j) := by
    unfold orderFourCodeword
    rw [orderFour_basis_row, maskParity_unit]
    exact congrFun hx j
  have H (n : ℕ) : ∀ i : OrderFourCoord, i.val = n → orderFourCodeword x i = w i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      by_cases hd : ∃ a : Fin 4, orderFourDigit i a = 2
      · obtain ⟨a, ha⟩ := hd
        have h1 : (orderFourLower i a 1).val < n :=
          hi ▸ orderFour_lower_lt i a 1 (by decide) ha
        have h2 : (orderFourLower i a 2).val < n :=
          hi ▸ orderFour_lower_lt i a 2 (by decide) ha
        rw [orderFour_axis_codeword x i a ha, ih _ h1 _ rfl, ih _ h2 _ rfl]
        exact (even_triplet_first _ _ _ (heven i a ha)).symm
      · have hnd : ∀ a : Fin 4, orderFourDigit i a ≠ 2 :=
          fun a ha => hd ⟨a, ha⟩
        have he := hb (orderFourBasisIndex i)
        rwa [orderFour_nondouble_is_basis i hnd] at he
  exact ⟨x, funext fun i => H i.val i rfl⟩

/-- A law satisfying the tested local parity readouts is the pushforward
of its uniquely defined pullback to the latent masks. -/
theorem orderFour_code_push_of_zero_axis_odd (p : (OrderFourCoord → Bool) → ℝ)
    (hp : ∀ w, 0 ≤ p w)
    (hchecks : ∀ i a, orderFourDigit i a = 2 →
      oddParityReadoutMass p i (orderFourLower i a 1) (orderFourLower i a 2) = 0) :
    orderFourCodePush (fun x => p (orderFourCodeword x)) = p := by
  funext w
  by_cases hw : w ∈ Set.range orderFourCodeword
  · obtain ⟨x, rfl⟩ := hw
    exact orderFour_code_push_at _ x
  · rw [orderFour_code_push_zero _ w hw]
    symm
    apply le_antisymm _ (hp w)
    by_contra! hpos
    apply hw
    apply orderFour_range_of_all_axis_even
    intro i a ha
    exact positive_word_even_of_zero_odd_readout p hp i
      (orderFourLower i a 1) (orderFourLower i a 2) (hchecks i a ha) w hpos

theorem orderFour_pullback_wyner (p : (OrderFourCoord → Bool) → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1)
    (hchecks : ∀ i a, orderFourDigit i a = 2 →
      oddParityReadoutMass p i (orderFourLower i a 1) (orderFourLower i a 2) = 0) :
    wynerCI p = entropy (fun x => p (orderFourCodeword x)) := by
  let q : Mask16 → ℝ := fun x => p (orderFourCodeword x)
  have he : orderFourCodePush q = p := orderFour_code_push_of_zero_axis_odd p hp hchecks
  have hq : ∑ x, q x = 1 := by rw [← orderFour_code_push_total q, he, hp1]
  change wynerCI p = entropy q
  calc
    wynerCI p = wynerCI (orderFourCodePush q) := congrArg wynerCI he.symm
    _ = entropy q := orderFour_code_push_wyner_eq_entropy q
      (fun x => hp (orderFourCodeword x)) hq

end Nightfall.GEv6
