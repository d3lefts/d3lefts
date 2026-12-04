import GEShadowLinear

/-! Exact maximal avoiding-space cardinalities and the resulting
annihilator-law entropy. The argument uses the kernel-checked
pivot-half cardinality identity, not an enumeration of subspace bases. -/
namespace Nightfall.GEv6
open Finset Real

theorem xorSpace_card_pow {n : ℕ} (H : Finset (BitVec n)) (hH : XorSpace H) :
    ∃ d : ℕ, H.card = 2^d := by
  have aux : ∀ c : ℕ, ∀ K : Finset (BitVec n), K.card = c → XorSpace K →
      ∃ d : ℕ, K.card = 2^d := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro K hc hK
      have hp : 0 < K.card := Finset.card_pos.mpr ⟨0,hK.1⟩
      by_cases he : K.card = 1
      · exact ⟨0,by simpa using he⟩
      · obtain ⟨v,hv,hv0,_⟩ := xorSpace_min_nonzero K hK (by omega)
        let J := pivotHalf K v.toNat.log2
        have hJ : XorSpace J := pivot_half_space K hK _
        have hcard : 2*J.card = K.card :=
          pivot_half_card K hK v hv v.toNat.log2 (leading_pivot_one v hv0)
        have hlt : J.card < c := by omega
        obtain ⟨d,hd⟩ := ih J.card hlt J rfl hJ
        refine ⟨d+1,?_⟩
        rw [Nat.pow_succ,← hd]
        omega
  exact aux H.card H rfl hH

theorem shadow3_card_le_64 (H : Finset Mask16) (hH : XorSpace H)
    (ha : avoidsRankBall 3 H) : H.card ≤ 64 := by
  have h := shadow3_no_seven H hH ha
  obtain ⟨d,hd⟩ := xorSpace_card_pow H hH
  have hd6 : d ≤ 6 := by
    by_contra! hn
    have he : 128 ≤ 2^d := by
      calc
        128 = (2:ℕ)^7 := by decide
        _ ≤ _ := by gcongr
    omega
  calc
    H.card = 2^d := hd
    _ ≤ 2^6 := by gcongr
    _ = 64 := by decide

theorem shadow4_card_le_4 (H : Finset Mask16) (hH : XorSpace H)
    (ha : avoidsRankBall 4 H) : H.card ≤ 4 := by
  have h := order_four_shadow4_collision (annihilatorLaw H)
    (annihilator_law_nonnegative H hH) (annihilator_law_total H hH)
    (annihilator_law_shadow 4 H ha)
  rw [annihilator_law_collision] at h
  have hlt : H.card < 8 := by
    by_contra! hn
    have hr : (8:ℝ) ≤ H.card := by exact_mod_cast hn
    norm_num at h
    linarith
  obtain ⟨d,hd⟩ := xorSpace_card_pow H hH
  have hd2 : d ≤ 2 := by
    by_contra! hn
    have he : 8 ≤ 2^d := by
      calc
        8 = (2:ℕ)^3 := by decide
        _ ≤ _ := by gcongr
    omega
  calc
    H.card = 2^d := hd
    _ ≤ 2^2 := by gcongr
    _ = 4 := by decide

/-- Exact maximum in the actual rank-ball avoidance model. -/
theorem locality3_avoiding_space_optimum :
    (∃ H : Finset Mask16, XorSpace H ∧ avoidsRankBall 3 H ∧ H.card = 64) ∧
    (∀ H : Finset Mask16, XorSpace H → avoidsRankBall 3 H → H.card ≤ 64) := by
  exact ⟨⟨(spanMaskList locality3Basis).toFinset,spanMask_space _,
    spanMask_avoids _ _ locality3_witness_rank,locality3_witness_card⟩,
    shadow3_card_le_64⟩

theorem locality4_avoiding_space_optimum :
    (∃ H : Finset Mask16, XorSpace H ∧ avoidsRankBall 4 H ∧ H.card = 4) ∧
    (∀ H : Finset Mask16, XorSpace H → avoidsRankBall 4 H → H.card ≤ 4) := by
  exact ⟨⟨(spanMaskList locality4Basis).toFinset,spanMask_space _,
    spanMask_avoids _ _ locality4_witness_checked.2,locality4_witness_checked.1⟩,
    shadow4_card_le_4⟩

theorem locality3_linear_shadow_entropy :
    (∃ H : Finset Mask16, XorSpace H ∧ avoidsRankBall 3 H ∧
      entropy (annihilatorLaw H) = 10*Real.log 2) ∧
    (∀ H : Finset Mask16, XorSpace H → avoidsRankBall 3 H →
      10*Real.log 2 ≤ entropy (annihilatorLaw H)) := by
  obtain ⟨⟨H,hH,ha,hc⟩,hmax⟩ := locality3_avoiding_space_optimum
  have hlog : Real.log (1024:ℝ) = 10*Real.log 2 := by
    rw [show (1024:ℝ) = 2^10 by norm_num,Real.log_pow]
    norm_num
  refine ⟨⟨H,hH,ha,?_⟩,?_⟩
  · rw [annihilator_law_entropy H hH,hc]
    norm_num at hlog ⊢ <;> exact hlog
  · intro K hK hk
    rw [annihilator_law_entropy K hK,← hlog]
    have hpos : 0 < (K.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0,hK.1⟩
    have hcard : (K.card:ℝ) ≤ 64 := by exact_mod_cast hmax K hK hk
    apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ hpos).mpr
    linarith

theorem locality4_linear_shadow_entropy :
    (∃ H : Finset Mask16, XorSpace H ∧ avoidsRankBall 4 H ∧
      entropy (annihilatorLaw H) = 14*Real.log 2) ∧
    (∀ H : Finset Mask16, XorSpace H → avoidsRankBall 4 H →
      14*Real.log 2 ≤ entropy (annihilatorLaw H)) := by
  obtain ⟨⟨H,hH,ha,hc⟩,hmax⟩ := locality4_avoiding_space_optimum
  have hlog : Real.log (16384:ℝ) = 14*Real.log 2 := by
    rw [show (16384:ℝ) = 2^14 by norm_num,Real.log_pow]
    norm_num
  refine ⟨⟨H,hH,ha,?_⟩,?_⟩
  · rw [annihilator_law_entropy H hH,hc]
    norm_num at hlog ⊢ <;> exact hlog
  · intro K hK hk
    rw [annihilator_law_entropy K hK,← hlog]
    have hpos : 0 < (K.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0,hK.1⟩
    have hcard : (K.card:ℝ) ≤ 4 := by exact_mod_cast hmax K hK hk
    apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ hpos).mpr
    linarith

end Nightfall.GEv6
