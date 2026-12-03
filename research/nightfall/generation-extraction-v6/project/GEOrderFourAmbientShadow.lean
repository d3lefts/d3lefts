import GEOrderFourCodeSupport
import GEReadoutShadowConverse

/-! Actual finite-coordinate marginal feasibility, using event masses.
The event formulation includes the point masses and avoids assuming
the parity constraints as separate data. -/
namespace Nightfall.GEv6
open Finset Classical
open Nightfall.Route1Polylog

noncomputable def codeAmbientEvent
    (p : (OrderFourCoord → Bool) → ℝ) (E : (OrderFourCoord → Bool) → Prop) : ℝ :=
  ∑ w, (if E w then p w else 0)

theorem code_push_event (p : Mask16 → ℝ) (E : (OrderFourCoord → Bool) → Prop) :
    codeAmbientEvent (orderFourCodePush p) E =
      (∑ x, (if E (orderFourCodeword x) then p x else 0)) := by
  classical
  unfold codeAmbientEvent
  calc
    _ = ∑ w, ∑ x, (if orderFourCodeword x = w ∧ E w then p x else 0) := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : E w <;> simp [orderFourCodePush, hw]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (orderFourCodeword x)]
      · simp
      · intro w _ hne
        simp [Ne.symm hne]
      · simp

def ambientCoordinateReadout (is : List OrderFourCoord) (w : OrderFourCoord → Bool) :
    Fin is.length → Bool := fun j => w (is.get j)

def orderFourAmbientMatch (k : ℕ) (p : (OrderFourCoord → Bool) → ℝ) : Prop :=
  ∀ (is : List OrderFourCoord), is.length ≤ k →
    ∀ E : (Fin is.length → Bool) → Prop,
      codeAmbientEvent p (fun w => E (ambientCoordinateReadout is w)) =
        codeAmbientEvent (orderFourCodePush orderFourUniformLaw)
          (fun w => E (ambientCoordinateReadout is w))

private theorem codeAmbientEvent_oddParity
    (p : (OrderFourCoord → Bool) → ℝ) (i j l : OrderFourCoord) :
    codeAmbientEvent p (fun w => ((w i ^^ w j) ^^ w l) = true) =
      oddParityReadoutMass p i j l := by
  unfold codeAmbientEvent oddParityReadoutMass
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : ((w i ^^ w j) ^^ w l) = true
  · simp only [if_pos h]
  · simp only [if_neg h]

theorem orderFour_axis_odd_reference_zero (i : OrderFourCoord) (a : Fin 4)
    (hd : orderFourDigit i a = 2) :
    oddParityReadoutMass (orderFourCodePush orderFourUniformLaw)
      i (orderFourLower i a 1) (orderFourLower i a 2) = 0 := by
  classical
  rw [← codeAmbientEvent_oddParity, code_push_event]
  apply Finset.sum_eq_zero
  intro x _
  rw [orderFour_axis_codeword x i a hd]
  cases orderFourCodeword x (orderFourLower i a 1) <;>
    cases orderFourCodeword x (orderFourLower i a 2) <;> simp

theorem orderFour_ambient_match_axis_zero (k : ℕ) (p : (OrderFourCoord → Bool) → ℝ)
    (hk : 3 ≤ k) (hmatch : orderFourAmbientMatch k p) (i : OrderFourCoord) (a : Fin 4)
    (hd : orderFourDigit i a = 2) :
    oddParityReadoutMass p i (orderFourLower i a 1) (orderFourLower i a 2) = 0 := by
  have he := hmatch [i, orderFourLower i a 1, orderFourLower i a 2] hk
    (fun w => ((w 0 ^^ w 1) ^^ w 2) = true)
  change codeAmbientEvent p
    (fun w => ((w i ^^ w (orderFourLower i a 1)) ^^ w (orderFourLower i a 2)) = true) =
    codeAmbientEvent (orderFourCodePush orderFourUniformLaw)
    (fun w => ((w i ^^ w (orderFourLower i a 1)) ^^ w (orderFourLower i a 2)) = true) at he
  simp only [codeAmbientEvent_oddParity] at he
  exact he.trans (orderFour_axis_odd_reference_zero i a hd)

theorem pure_rows_from_orderFour_coordinates (rs : List Mask16)
    (hr : ∀ r ∈ rs, r ∈ pureBV) :
    ∃ is : List OrderFourCoord, is.map orderFourRow = rs := by
  induction rs with
  | nil => exact ⟨[], rfl⟩
  | cons r rs ih =>
    have h := hr r (by simp)
    unfold pureBV pureMasks at h
    obtain ⟨m, hm, hmr⟩ := Finset.mem_image.mp h
    obtain ⟨i, hi, him⟩ := Finset.mem_image.mp hm
    obtain ⟨is, he⟩ := ih (fun t ht => hr t (List.mem_cons_of_mem r ht))
    refine ⟨⟨i, Finset.mem_range.mp hi⟩ :: is, ?_⟩
    simp only [List.map_cons, he]
    have hrow : orderFourRow ⟨i, Finset.mem_range.mp hi⟩ = r := by
      unfold orderFourRow
      rw [him, hmr]
    rw [hrow]

theorem orderFour_readout_coordinate_map (is : List OrderFourCoord) (x : Mask16) :
    (fun j : Fin (is.map orderFourRow).length =>
      ambientCoordinateReadout is (orderFourCodeword x) (Fin.cast (by simp) j)) =
        shadowReadout (is.map orderFourRow) x := by
  funext j
  simp [ambientCoordinateReadout, orderFourCodeword, shadowReadout, List.get_eq_getElem, List.getElem_map]

theorem orderFour_encoded_match_walsh (k : ℕ) (q : Mask16 → ℝ)
    (hmatch : orderFourAmbientMatch k (orderFourCodePush q)) : shadowVanish k q := by
  apply readout_match_implies_shadowVanish
  intro rs hlen hr w
  obtain ⟨is, rfl⟩ := pure_rows_from_orderFour_coordinates rs hr
  have hw := hmatch is (by simpa using hlen)
    (fun z => (fun j : Fin (is.map orderFourRow).length => z (Fin.cast (by simp) j)) = w)
  rw [code_push_event, code_push_event] at hw
  simp_rw [orderFour_readout_coordinate_map] at hw
  exact hw

/-- The actual ambient feasible law pulls back to a normalized mask
law with rank-ball moments, and its actual Wyner cost is the pullback
entropy. There is no assumed support or moment hypothesis. -/
theorem orderFour_ambient_shadow_reduce (k : ℕ) (p : (OrderFourCoord → Bool) → ℝ)
    (hk : 3 ≤ k) (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1)
    (hmatch : orderFourAmbientMatch k p) :
    ∃ q : Mask16 → ℝ, (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
      orderFourCodePush q = p ∧ shadowVanish k q ∧ wynerCI p = entropy q := by
  let q : Mask16 → ℝ := fun x => p (orderFourCodeword x)
  have hchecks := orderFour_ambient_match_axis_zero k p hk hmatch
  have he : orderFourCodePush q = p := orderFour_code_push_of_zero_axis_odd p hp hchecks
  have hq : ∑ x, q x = 1 := by rw [← orderFour_code_push_total q, he, hp1]
  refine ⟨q, fun x => hp (orderFourCodeword x), hq, he, ?_, ?_⟩
  · apply orderFour_encoded_match_walsh k q
    rw [he]
    exact hmatch
  · exact orderFour_pullback_wyner p hp hp1 hchecks

end Nightfall.GEv6
