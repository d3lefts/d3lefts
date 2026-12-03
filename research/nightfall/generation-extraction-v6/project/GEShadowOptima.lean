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

theorem spanMask_space (B : List Mask16) : XorSpace (spanMaskList B).toFinset := by
  induction B with
  | nil => simp [spanMaskList,XorSpace]
  | cons b B ih =>
    let S := (spanMaskList B).toFinset
    have hmem (x : Mask16) : x ∈ (spanMaskList (b::B)).toFinset ↔
        x ∈ S ∨ ∃ y ∈ S, y ^^^ b = x := by
      simp [S,spanMaskList,List.mem_map]
    refine ⟨(hmem 0).mpr (Or.inl ih.1),?_⟩
    intro x hx y hy
    rcases (hmem x).mp hx with hx | ⟨u,hu,rfl⟩
    · rcases (hmem y).mp hy with hy | ⟨v,hv,rfl⟩
      · exact (hmem _).mpr (Or.inl (ih.2 x hx y hy))
      · exact (hmem _).mpr (Or.inr ⟨x ^^^ v,ih.2 x hx v hv,by ac_rfl⟩)
    · rcases (hmem y).mp hy with hy | ⟨v,hv,rfl⟩
      · exact (hmem _).mpr (Or.inr ⟨u ^^^ y,ih.2 u hu y hy,by ac_rfl⟩)
      · have he : (u ^^^ b) ^^^ (v ^^^ b) = u ^^^ v := by
          calc
            _ = (u ^^^ v) ^^^ (b ^^^ b) := by ac_rfl
            _ = _ := by rw [BitVec.xor_self,BitVec.xor_zero]
        rw [he]
        exact (hmem _).mpr (Or.inl (ih.2 u hu v hv))

theorem spanMask_avoids (B : List Mask16) (k : ℕ)
    (h : (spanMaskList B).all (fun x => decide (x = 0 ∨ k < maskRank x)) = true) :
    avoidsRankBall k (spanMaskList B).toFinset := by
  intro x hx h0 hb
  have hh := of_decide_eq_true (List.all_eq_true.mp h x (List.mem_toFinset.mp hx))
  have hr := (order_four_rank_realization k x).mp hb
  exact (not_lt_of_ge hr) (hh.resolve_left h0)

def locality4Basis : List Mask16 := [46701,2998] -- 0xb66d, 0x0bb6
def locality5Basis : List Mask16 := [27581,48598]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem locality4_witness_checked :
    (spanMaskList locality4Basis).toFinset.card = 4 ∧
      (spanMaskList locality4Basis).all (fun x => decide (x = 0 ∨ 4 < maskRank x)) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem locality5_witness_checked :
    (spanMaskList locality5Basis).toFinset.card = 4 ∧
      (spanMaskList locality5Basis).all (fun x => decide (x = 0 ∨ 5 < maskRank x)) = true := by
  decide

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

theorem annihilator_law_atom (H : Finset Mask16) (hH : XorSpace H) (x : Mask16) :
    annihilatorLaw H x = 0 ∨ annihilatorLaw H x = (H.card : ℝ)/65536 := by
  classical
  by_cases h : ∃ v ∈ H, maskWalshSign v x = -1
  · obtain ⟨v,hv,hf⟩ := h
    left
    simp [annihilatorLaw,freq_walsh_zero_of_flip H hH x v hv hf]
  · right
    have he : ∀ v ∈ H, maskWalshSign v x = 1 := by
      intro v hv
      have hn : maskWalshSign v x ≠ -1 := fun he => h ⟨v,hv,he⟩
      unfold maskWalshSign at hn ⊢
      by_cases hh : maskParity v x <;> simp_all
    rw [annihilatorLaw,freq_walsh_card_of_no_flip H x he]

theorem annihilator_law_entropy (H : Finset Mask16) (hH : XorSpace H) :
    entropy (annihilatorLaw H) = Real.log (65536/(H.card:ℝ)) := by
  have hpos : 0 < (H.card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0,hH.1⟩
  let a : ℝ := (H.card:ℝ)/65536
  have he (x : Mask16) : Real.negMulLog (annihilatorLaw H x) =
      -(annihilatorLaw H x)*Real.log a := by
    rcases annihilator_law_atom H hH x with h | h
    · simp [h]
    · rw [h]
      rfl
  unfold entropy
  simp_rw [he]
  rw [← Finset.sum_mul,Finset.sum_neg_distrib,annihilator_law_total H hH]
  dsimp [a]
  rw [Real.log_div hpos.ne' (by norm_num),Real.log_div (by norm_num) hpos.ne']
  ring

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
