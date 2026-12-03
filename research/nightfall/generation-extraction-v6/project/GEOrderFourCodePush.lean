import GEConcreteShadow
import GEShadowParityWyner

/-! The concrete order-four codeword map has 81 coordinates indexed by
the 81 pure tensor rows, is injective on all 16-bit masks, and carries
explicit three-coordinate parity checks. No sum over the ambient
Boolean cube is evaluated by reflection. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.Route1Polylog

abbrev OrderFourCoord := Fin 81

def orderFourRow (i : OrderFourCoord) : Mask16 := BitVec.ofNat 16 (pureMask i.val)

def orderFourCodeword (x : Mask16) : OrderFourCoord → Bool :=
  fun i => maskParity (orderFourRow i) x

def orderFourBasisCoord (i : Fin 16) : OrderFourCoord :=
  ⟨i.val % 2 + 3 * (i.val / 2 % 2) + 9 * (i.val / 4 % 2) +
    27 * (i.val / 8 % 2), by omega⟩

theorem orderFour_basis_row (i : Fin 16) :
    orderFourRow (orderFourBasisCoord i) = BitVec.ofNat 16 (2 ^ i.val) := by
  fin_cases i <;> decide

theorem orderFour_codeword_injective : Function.Injective orderFourCodeword := by
  intro x y h
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have hz := congrFun h (orderFourBasisCoord ⟨i, hi⟩)
  change maskParity (orderFourRow (orderFourBasisCoord ⟨i, hi⟩)) x =
    maskParity (orderFourRow (orderFourBasisCoord ⟨i, hi⟩)) y at hz
  rw [orderFour_basis_row, maskParity_unit, maskParity_unit] at hz
  exact hz

def orderFourLineNext (i : OrderFourCoord) : OrderFourCoord :=
  ⟨3 * (i.val / 3) + ((i.val + 1) % 3), by omega⟩

def orderFourLineLast (i : OrderFourCoord) : OrderFourCoord :=
  ⟨3 * (i.val / 3) + ((i.val + 2) % 3), by omega⟩

theorem orderFour_line_next_ne (i : OrderFourCoord) :
    orderFourLineNext i ≠ i := by
  fin_cases i <;> decide

theorem orderFour_line_last_ne (i : OrderFourCoord) :
    orderFourLineLast i ≠ i := by
  fin_cases i <;> decide

set_option maxHeartbeats 0 in
theorem orderFour_line_row_xor (i : OrderFourCoord) :
    orderFourRow i ^^^ orderFourRow (orderFourLineNext i) =
      orderFourRow (orderFourLineLast i) := by
  fin_cases i <;> decide

theorem orderFour_codeword_line_even (x : Mask16) (i : OrderFourCoord) :
    ((orderFourCodeword x i ^^ orderFourCodeword x (orderFourLineNext i)) ^^
      orderFourCodeword x (orderFourLineLast i)) = false := by
  have h : (orderFourCodeword x i ^^ orderFourCodeword x (orderFourLineNext i)) =
      orderFourCodeword x (orderFourLineLast i) := by
    apply maskBit_injective
    unfold orderFourCodeword
    rw [maskBit_xor, ← maskDot_eq_parity, ← maskDot_eq_parity, ← maskDot_eq_parity,
      ← maskDot_xor_left, orderFour_line_row_xor]
  rw [h]
  cases orderFourCodeword x (orderFourLineLast i) <;> decide

noncomputable def orderFourCodePush (p : Mask16 → ℝ) (w : OrderFourCoord → Bool) : ℝ :=
  ∑ x, (if orderFourCodeword x = w then p x else 0)

theorem orderFour_code_push_at (p : Mask16 → ℝ) (x : Mask16) :
    orderFourCodePush p (orderFourCodeword x) = p x := by
  classical
  unfold orderFourCodePush
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hne
    exact if_neg (fun h => hne (orderFour_codeword_injective h))
  · simp

theorem orderFour_code_push_zero (p : Mask16 → ℝ) (w : OrderFourCoord → Bool)
    (hn : w ∉ Set.range orderFourCodeword) :
    orderFourCodePush p w = 0 := by
  unfold orderFourCodePush
  apply Finset.sum_eq_zero
  intro x _
  exact if_neg (fun hx => hn ⟨x, hx⟩)

theorem orderFour_code_push_nonnegative (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (w : OrderFourCoord → Bool) :
    0 ≤ orderFourCodePush p w := by
  exact Finset.sum_nonneg (fun x _ => by split <;> first | exact hp x | exact le_rfl)

theorem orderFour_code_push_total (p : Mask16 → ℝ) :
    (∑ w, orderFourCodePush p w) = ∑ x, p x := by
  classical
  unfold orderFourCodePush
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (orderFourCodeword x)]
  · simp
  · intro w _ hne
    exact if_neg (Ne.symm hne)
  · simp

theorem orderFour_code_push_entropy (p : Mask16 → ℝ) :
    entropy (orderFourCodePush p) = entropy p := by
  classical
  let S : Finset (OrderFourCoord → Bool) := univ.image orderFourCodeword
  unfold entropy
  calc
    _ = ∑ w ∈ S, Real.negMulLog (orderFourCodePush p w) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro w _ hn
      have hnr : w ∉ Set.range orderFourCodeword := by
        rintro ⟨x, rfl⟩
        exact hn (Finset.mem_image.mpr ⟨x, mem_univ x, rfl⟩)
      rw [orderFour_code_push_zero p w hnr]
      simp [Real.negMulLog]
    _ = _ := by
      unfold S
      rw [Finset.sum_image (fun _ _ _ _ h => orderFour_codeword_injective h)]
      exact Finset.sum_congr rfl (fun x _ => congrArg Real.negMulLog (orderFour_code_push_at p x))

theorem orderFour_code_push_odd_zero (p : Mask16 → ℝ) (i : OrderFourCoord) :
    oddParityReadoutMass (orderFourCodePush p) i
      (orderFourLineNext i) (orderFourLineLast i) = 0 := by
  unfold oddParityReadoutMass
  apply Finset.sum_eq_zero
  intro w _
  split
  next h =>
    apply orderFour_code_push_zero p w
    rintro ⟨x, rfl⟩
    rw [orderFour_codeword_line_even x i] at h
    contradiction
  next => rfl

/-- The actual finite-latent Wyner cost of an encoded order-four law
is exactly the entropy of the 16-bit input law. -/
theorem orderFour_code_push_wyner_eq_entropy (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    wynerCI (orderFourCodePush p) = entropy p := by
  have checks (i : OrderFourCoord) : ∃ j l, j ≠ i ∧ l ≠ i ∧
      oddParityReadoutMass (orderFourCodePush p) i j l = 0 :=
    ⟨orderFourLineNext i, orderFourLineLast i, orderFour_line_next_ne i,
      orderFour_line_last_ne i, orderFour_code_push_odd_zero p i⟩
  exact (wyner_eq_entropy_of_zero_odd_readouts _ (orderFour_code_push_nonnegative p hp)
    ((orderFour_code_push_total p).trans hp1) checks).trans (orderFour_code_push_entropy p)

end Nightfall.GEv6
