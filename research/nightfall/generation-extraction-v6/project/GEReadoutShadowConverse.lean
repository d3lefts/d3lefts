import GEReadoutShadow

/-! Converse transfer: every matching rank-ball moment gives equality of
actual readout distributions. The binary indicator recursion is exact and
does not assume a second Fourier table on the readout alphabet. -/
namespace Nightfall.GEv6
open Finset

theorem shadowRank_rows_reach (rs : List Mask16)
    (hr : ∀ r ∈ rs, r ∈ pureBV) :
    rankReach pureBV rs.length (shadowRowXor rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change rankReach pureBV (rs.length + 1) (r ^^^ shadowRowXor rs)
    apply Or.inr
    refine ⟨r, hr r (by simp), ?_⟩
    rw [BitVec.xor_comm r (shadowRowXor rs), BitVec.xor_assoc,
      BitVec.xor_self, BitVec.xor_zero]
    exact ih (fun t ht => hr t (List.mem_cons_of_mem r ht))

theorem shadowReadout_cons_eq (r : Mask16) (rs : List Mask16) (x : Mask16)
    (w : Fin (r :: rs).length → Bool) :
    shadowReadout (r :: rs) x = w ↔
    maskParity r x = w 0 ∧ shadowReadout rs x = fun i => w i.succ := by
  constructor
  · intro h
    refine ⟨congrFun h 0, ?_⟩
    funext i
    exact congrFun h i.succ
  · rintro ⟨h0, ht⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0
    · exact congrFun ht j

noncomputable def shadowSignedMass (p : Mask16 → ℝ) (u : Mask16)
    (rs : List Mask16) (w : Fin rs.length → Bool) : ℝ :=
  ∑ x, (if shadowReadout rs x = w then p x * (maskWalshSign u x : ℝ) else 0)

theorem shadowSignedMass_nil (p : Mask16 → ℝ) (u : Mask16) (w : Fin 0 → Bool) :
    shadowSignedMass p u [] w = realMaskWalsh p u := by
  unfold shadowSignedMass realMaskWalsh
  apply Finset.sum_congr rfl
  intro x _
  have hw : shadowReadout [] x = w := by
    funext i
    exact Fin.elim0 i
  rw [if_pos hw, maskSign_symm u x]

theorem shadowSignedMass_zero (p : Mask16 → ℝ) (rs : List Mask16)
    (w : Fin rs.length → Bool) :
    shadowSignedMass p 0 rs w = shadowReadoutMass p rs w := by
  unfold shadowSignedMass shadowReadoutMass
  apply Finset.sum_congr rfl
  intro x _
  rw [maskSign_zero x]
  norm_num

theorem shadowSignedMass_cons (p : Mask16 → ℝ) (u r : Mask16) (rs : List Mask16)
    (w : Fin (r :: rs).length → Bool) :
    shadowSignedMass p u (r :: rs) w =
      (shadowSignedMass p u rs (fun i => w i.succ) +
        (if w 0 then (-1:ℝ) else 1) *
          shadowSignedMass p (r ^^^ u) rs (fun i => w i.succ)) / 2 := by
  classical
  unfold shadowSignedMass
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp only [shadowReadout_cons_eq, maskWalshSign_xor, Int.cast_mul]
  by_cases ht : shadowReadout rs x = fun i => w i.succ
  · cases hp : maskParity r x <;> cases hw : w 0 <;>
      cases hu : maskParity u x <;> simp [ht, maskWalshSign, hp, hw, hu] <;> ring
  · simp [ht]

/-- Weighted readout masses agree when every Walsh moment expressible
within the joint row budget agrees. -/
theorem shadowSignedMass_match (k : ℕ) (p q : Mask16 → ℝ)
    (hm : ∀ v ∈ bvRankBall pureBV k, realMaskWalsh p v = realMaskWalsh q v)
    (rs before : List Mask16) (hw : before.length + rs.length ≤ k)
    (hbefore : ∀ r ∈ before, r ∈ pureBV) (hrs : ∀ r ∈ rs, r ∈ pureBV)
    (w : Fin rs.length → Bool) :
    shadowSignedMass p (shadowRowXor before) rs w =
      shadowSignedMass q (shadowRowXor before) rs w := by
  induction rs generalizing before with
  | nil =>
    rw [shadowSignedMass_nil, shadowSignedMass_nil]
    apply hm
    apply (bv_rankBall_iff_reach pureBV k _).mpr
    exact rankReach_mono pureBV before.length k _ (by simpa using hw)
      (shadowRank_rows_reach before hbefore)
  | cons r rs ih =>
    rw [shadowSignedMass_cons, shadowSignedMass_cons]
    have htail : ∀ t ∈ rs, t ∈ pureBV :=
      fun t ht => hrs t (List.mem_cons_of_mem r ht)
    have hbud : before.length + rs.length ≤ k := by
      simp only [List.length_cons] at hw
      omega
    have hbud' : (r :: before).length + rs.length ≤ k := by
      simp only [List.length_cons] at hw ⊢
      omega
    have hb' : ∀ t ∈ r :: before, t ∈ pureBV := by
      intro t ht
      rcases List.mem_cons.mp ht with ht | ht
      · subst t
        exact hrs r (by simp)
      · exact hbefore t ht
    have h₁ := ih before hbud hbefore htail (fun i => w i.succ)
    have h₂ := ih (r :: before) hbud' hb' htail (fun i => w i.succ)
    change shadowSignedMass p (r ^^^ shadowRowXor before) rs (fun i => w i.succ) =
      shadowSignedMass q (r ^^^ shadowRowXor before) rs (fun i => w i.succ) at h₂
    rw [h₁, h₂]

theorem orderFourUniform_total : ∑ x, orderFourUniformLaw x = 1 := by
  simp [orderFourUniformLaw, Finset.sum_const, nsmul_eq_mul, mask16_card] <;> norm_num

theorem shadowVanish_implies_readout_match (k : ℕ) (p : Mask16 → ℝ)
    (hp : ∑ x, p x = 1) (hv : shadowVanish k p)
    (rs : List Mask16) (hlen : rs.length ≤ k)
    (hr : ∀ r ∈ rs, r ∈ pureBV) (w : Fin rs.length → Bool) :
    shadowReadoutMass p rs w = shadowReadoutMass orderFourUniformLaw rs w := by
  have hm (v : Mask16) (hmem : v ∈ bvRankBall pureBV k) :
      realMaskWalsh p v = realMaskWalsh orderFourUniformLaw v := by
    by_cases h : v = 0
    · subst v
      rw [realMaskWalsh_zero, realMaskWalsh_zero, hp, orderFourUniform_total]
    · rw [hv v hmem h, orderFourUniform_walsh_zero v h]
  have ht := shadowSignedMass_match k p orderFourUniformLaw hm rs []
    (by simpa using hlen) (by simp) hr w
  simpa only [shadowRowXor, shadowSignedMass_zero] using ht

theorem readout_match_iff_shadowVanish (k : ℕ) (p : Mask16 → ℝ)
    (hp : ∑ x, p x = 1) :
    (∀ (rs : List Mask16), rs.length ≤ k →
      (∀ r ∈ rs, r ∈ pureBV) →
      ∀ w, shadowReadoutMass p rs w = shadowReadoutMass orderFourUniformLaw rs w)
      ↔ shadowVanish k p :=
  ⟨readout_match_implies_shadowVanish k p, shadowVanish_implies_readout_match k p hp⟩

end Nightfall.GEv6
