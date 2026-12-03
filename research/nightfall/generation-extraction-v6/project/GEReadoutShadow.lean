import GEConcreteShadow

/-! Actual ordered binary readouts on the order-four mask law. Matching
all readout distributions of size at most k implies that all nonzero
Walsh moments in the rank ball vanish. Repetitions are allowed in the
ordered readout; they do not change its underlying information. -/
namespace Nightfall.GEv6
open Finset

def shadowRowXor : List Mask16 → Mask16
  | [] => 0
  | r :: rs => r ^^^ shadowRowXor rs

def shadowReadout (rs : List Mask16) (x : Mask16) : Fin rs.length → Bool :=
  fun i => maskParity (rs.get i) x

def shadowReadoutSign : (n : ℕ) → (Fin n → Bool) → ℤ
  | 0, _ => 1
  | n+1, w => (if w 0 then -1 else 1) * shadowReadoutSign n (fun i => w i.succ)

theorem shadowReadout_sign_eq (rs : List Mask16) (x : Mask16) :
    shadowReadoutSign rs.length (shadowReadout rs x) =
      maskWalshSign (shadowRowXor rs) x := by
  induction rs with
  | nil => exact (maskSign_zero x).symm
  | cons r rs ih =>
    change (maskWalshSign r x) * shadowReadoutSign rs.length (shadowReadout rs x) =
      maskWalshSign (r ^^^ shadowRowXor rs) x
    rw [ih, maskWalshSign_xor]

theorem shadowRank_represented_by_rows (k : ℕ) (u : Mask16)
    (h : rankReach pureBV k u) :
    ∃ rs : List Mask16, rs.length ≤ k ∧ (∀ r ∈ rs, r ∈ pureBV) ∧
      shadowRowXor rs = u := by
  induction k generalizing u with
  | zero =>
    change u = 0 at h
    exact ⟨[], by simp, by simp, h.symm⟩
  | succ k ih =>
    change rankReach pureBV k u ∨
      (∃ r ∈ pureBV, rankReach pureBV k (u ^^^ r)) at h
    rcases h with h | ⟨r, hr, h⟩
    · obtain ⟨rs, hlen, hrows, hu⟩ := ih u h
      exact ⟨rs, hlen.trans (Nat.le_succ k), hrows, hu⟩
    · obtain ⟨rs, hlen, hrows, hu⟩ := ih (u ^^^ r) h
      refine ⟨r :: rs, Nat.succ_le_succ hlen, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with hv | hv
        · simpa [hv] using hr
        · exact hrows v hv
      · change r ^^^ shadowRowXor rs = u
        rw [hu, BitVec.xor_comm u r, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

noncomputable def shadowReadoutMass (p : Mask16 → ℝ) (rs : List Mask16)
    (w : Fin rs.length → Bool) : ℝ :=
  ∑ x, if shadowReadout rs x = w then p x else 0

theorem shadowReadout_moment (p : Mask16 → ℝ) (rs : List Mask16) :
    (∑ w : Fin rs.length → Bool,
      (shadowReadoutMass p rs w * (shadowReadoutSign rs.length w : ℝ))) =
      realMaskWalsh p (shadowRowXor rs) := by
  classical
  unfold shadowReadoutMass realMaskWalsh
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (shadowReadout rs x)]
  · simp [shadowReadout_sign_eq, maskSign_symm (shadowRowXor rs) x]
  · intro w _ hne
    simp [Ne.symm hne]
  · simp

noncomputable def orderFourUniformLaw : Mask16 → ℝ := fun _ => 1/65536

theorem orderFourUniform_walsh_zero (u : Mask16) (hu : u ≠ 0) :
    realMaskWalsh orderFourUniformLaw u = 0 := by
  unfold realMaskWalsh orderFourUniformLaw
  rw [← Finset.mul_sum, maskSign_sum u hu, mul_zero]

/-- The hypotheses use actual joint readout masses, not pre-assumed
Walsh conditions. This transfers arbitrary-law collision/entropy caps
to laws whose coordinate readouts match the uniform code. -/
theorem readout_match_implies_shadowVanish (k : ℕ) (p : Mask16 → ℝ)
    (hmatch : ∀ (rs : List Mask16), rs.length ≤ k →
      (∀ r ∈ rs, r ∈ pureBV) →
      ∀ w, shadowReadoutMass p rs w = shadowReadoutMass orderFourUniformLaw rs w) :
    shadowVanish k p := by
  intro u hu hne
  obtain ⟨rs, hlen, hrows, hx⟩ :=
    shadowRank_represented_by_rows k u ((bv_rankBall_iff_reach pureBV k u).mp hu)
  rw [← hx, ← shadowReadout_moment p rs]
  simp_rw [hmatch rs hlen hrows]
  rw [shadowReadout_moment orderFourUniformLaw rs, hx]
  exact orderFourUniform_walsh_zero u hne

end Nightfall.GEv6
