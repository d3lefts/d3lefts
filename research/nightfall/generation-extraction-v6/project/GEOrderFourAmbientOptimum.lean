import GEOrderFourAmbientShadow

/-! Converse feasibility of the actual ambient marginals, closing
the source-level model correspondence in both directions. -/
namespace Nightfall.GEv6
open Finset Classical
open Nightfall.Route1Polylog

theorem orderFour_rows_are_pure (is : List OrderFourCoord)
    (r : Mask16) (hr : r ∈ is.map orderFourRow) : r ∈ pureBV := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  unfold orderFourRow pureBV pureMasks
  exact Finset.mem_image.mpr ⟨pureMask i.val,
    Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩, rfl⟩

theorem maskReadout_event_via_masses (q : Mask16 → ℝ) (rs : List Mask16)
    (E : (Fin rs.length → Bool) → Prop) :
    (∑ x, (if E (shadowReadout rs x) then q x else 0)) =
      ∑ w, (if E w then shadowReadoutMass q rs w else 0) := by
  classical
  symm
  calc
    _ = ∑ w, ∑ x, (if shadowReadout rs x = w ∧ E w then q x else 0) := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : E w <;> simp [shadowReadoutMass, h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (shadowReadout rs x)]
      · simp
      · intro w _ hn
        simp [Ne.symm hn]
      · simp

theorem orderFour_code_event_as_row_event (q : Mask16 → ℝ)
    (is : List OrderFourCoord) (E : (Fin is.length → Bool) → Prop) :
    codeAmbientEvent (orderFourCodePush q) (fun w => E (ambientCoordinateReadout is w)) =
      ∑ v : Fin (is.map orderFourRow).length → Bool,
        (if E (fun j => v (Fin.cast (by simp) j))
          then shadowReadoutMass q (is.map orderFourRow) v else 0) := by
  classical
  rw [code_push_event, ← maskReadout_event_via_masses q (is.map orderFourRow)
    (fun v => E (fun j => v (Fin.cast (by simp) j)))]
  apply Finset.sum_congr rfl
  intro x _
  have h₀ := orderFour_readout_coordinate_map is x
  have he : (fun j : Fin is.length =>
      shadowReadout (is.map orderFourRow) x (Fin.cast (by simp) j)) =
      ambientCoordinateReadout is (orderFourCodeword x) := by
    rw [← h₀]
    funext j
    simp
  rw [he]

theorem orderFour_walsh_implies_encoded_match (k : ℕ) (q : Mask16 → ℝ)
    (hq : ∑ x, q x = 1) (hw : shadowVanish k q) :
    orderFourAmbientMatch k (orderFourCodePush q) := by
  intro is hlen E
  rw [orderFour_code_event_as_row_event, orderFour_code_event_as_row_event]
  apply Finset.sum_congr rfl
  intro v _
  have h := shadowVanish_implies_readout_match k q hq hw
    (is.map orderFourRow) (by simpa using hlen) (orderFour_rows_are_pure is) v
  rw [h]

/-- The ambient feasible objective values and the normalized,
nonnegative Walsh-shadow entropy values are literally the same set. -/
theorem orderFour_marginal_wyner_values (k : ℕ) (hk : 3 ≤ k) :
    {v : ℝ | ∃ p : (OrderFourCoord → Bool) → ℝ,
      (∀ w, 0 ≤ p w) ∧ (∑ w, p w = 1) ∧ orderFourAmbientMatch k p ∧ wynerCI p = v}
      =
    {v : ℝ | ∃ q : Mask16 → ℝ,
      (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧ shadowVanish k q ∧ entropy q = v} := by
  ext v
  constructor
  · rintro ⟨p, hp, hp1, hm, hv⟩
    obtain ⟨q, hq, hq1, _, hw, he⟩ := orderFour_ambient_shadow_reduce k p hk hp hp1 hm
    exact ⟨q, hq, hq1, hw, he.symm.trans hv⟩
  · rintro ⟨q, hq, hq1, hw, he⟩
    exact ⟨orderFourCodePush q, orderFour_code_push_nonnegative q hq,
      (orderFour_code_push_total q).trans hq1,
      orderFour_walsh_implies_encoded_match k q hq1 hw,
      (orderFour_code_push_wyner_eq_entropy q hq hq1).trans he⟩

theorem orderFour_marginal_wyner_infimum (k : ℕ) (hk : 3 ≤ k) :
    sInf {v : ℝ | ∃ p : (OrderFourCoord → Bool) → ℝ,
      (∀ w, 0 ≤ p w) ∧ (∑ w, p w = 1) ∧ orderFourAmbientMatch k p ∧ wynerCI p = v}
      =
    sInf {v : ℝ | ∃ q : Mask16 → ℝ,
      (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧ shadowVanish k q ∧ entropy q = v} :=
  congrArg sInf (orderFour_marginal_wyner_values k hk)

end Nightfall.GEv6
