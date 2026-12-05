import GEShadowLinear

/-! Exact maximal avoiding-space cardinalities and the resulting
annihilator-law entropy. The argument uses the kernel-checked
pivot-half cardinality identity, not an enumeration of subspace bases. -/
namespace Nightfall.GEv6
open Finset Real

theorem shadow3_card_le_64 (H : Finset Mask16) (hH : XorSpace H)
    (ha : avoidsRankBall 3 H) : H.card ≤ 64 := by
  have h := shadow3_no_seven H hH ha
  obtain ⟨d,hd⟩ := xorSpace_card_pow H hH
  have hd6 : d ≤ 6 := by
    by_contra! hn
    have he : 128 ≤ 2^d := by
      calc
        128 = (2:ℕ)^7 := by decide
        _ ≤ _ := by gcongr <;> omega
    omega
  calc
    H.card = 2^d := hd
    _ ≤ 2^6 := by gcongr
    _ = 64 := by decide

/-- Exact maximum in the actual rank-ball avoidance model. -/
theorem locality3_avoiding_space_optimum :
    (∃ H : Finset Mask16, XorSpace H ∧ avoidsRankBall 3 H ∧ H.card = 64) ∧
    (∀ H : Finset Mask16, XorSpace H → avoidsRankBall 3 H → H.card ≤ 64) := by
  exact ⟨⟨(spanMaskList locality3Basis).toFinset,spanMask_space _,
    spanMask_avoids _ _ locality3_witness_rank,locality3_witness_card⟩,
    shadow3_card_le_64⟩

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

end Nightfall.GEv6
