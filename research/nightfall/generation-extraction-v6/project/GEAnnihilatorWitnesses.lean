import GEConcreteShadow
import GEXorExclusionCore

/-! Analytic annihilator laws and lightweight witnesses, independent of the large tight-subspace exclusion. -/
namespace Nightfall.GEv6
open Finset Real

def freqIndicator (H : Finset Mask16) (s : Mask16) : ℝ :=
  if s ∈ H then 1 else 0

noncomputable def annihilatorLaw (H : Finset Mask16) (x : Mask16) : ℝ :=
  realMaskWalsh (freqIndicator H) x / 65536

theorem freqIndicator_translate (H : Finset Mask16) (hH : XorSpace H)
    (v : Mask16) (hv : v ∈ H) (x : Mask16) :
    freqIndicator H (v ^^^ x) = freqIndicator H x := by
  have he : v ^^^ x ∈ H ↔ x ∈ H := by
    constructor
    · intro h
      have hh := hH.2 v hv (v ^^^ x) h
      rwa [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor] at hh
    · intro h
      exact hH.2 v hv x h
  simp [freqIndicator,he]

theorem freq_walsh_zero_of_flip (H : Finset Mask16) (hH : XorSpace H)
    (x v : Mask16) (hv : v ∈ H) (hf : maskWalshSign v x = -1) :
    realMaskWalsh (freqIndicator H) x = 0 := by
  unfold realMaskWalsh
  have he := Equiv.sum_comp (maskXorEquiv v)
    (fun s => freqIndicator H s * (maskWalshSign s x : ℝ))
  change (∑ s : Mask16, freqIndicator H (v ^^^ s) *
      (maskWalshSign (v ^^^ s) x : ℝ)) =
    ∑ s : Mask16, freqIndicator H s * (maskWalshSign s x : ℝ) at he
  simp only [freqIndicator_translate H hH v hv, maskWalshSign_xor,
    Int.cast_mul,hf,Int.cast_neg,Int.cast_one,neg_one_mul,mul_neg,
    Finset.sum_neg_distrib] at he
  linarith

theorem freq_walsh_card_of_no_flip (H : Finset Mask16) (x : Mask16)
    (h : ∀ v ∈ H, maskWalshSign v x = 1) :
    realMaskWalsh (freqIndicator H) x = H.card := by
  classical
  unfold realMaskWalsh
  calc
    _ = ∑ s ∈ H, freqIndicator H s * (maskWalshSign s x : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      simp [freqIndicator,hs]
    _ = ∑ s ∈ H, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro s hs
      simp [freqIndicator,hs,h s hs]
    _ = _ := by simp

theorem annihilator_law_nonnegative (H : Finset Mask16) (hH : XorSpace H)
    (x : Mask16) : 0 ≤ annihilatorLaw H x := by
  classical
  unfold annihilatorLaw
  by_cases h : ∃ v ∈ H, maskWalshSign v x = -1
  · obtain ⟨v,hv,hf⟩ := h
    rw [freq_walsh_zero_of_flip H hH x v hv hf,zero_div]
  · have he : ∀ v ∈ H, maskWalshSign v x = 1 := by
      intro v hv
      have hn : maskWalshSign v x ≠ -1 := fun he => h ⟨v,hv,he⟩
      unfold maskWalshSign at hn ⊢
      by_cases h : maskParity v x <;> simp_all
    rw [freq_walsh_card_of_no_flip H x he]
    positivity

/-- Actual Walsh inversion on the 16-bit binary coefficient space. -/
theorem real_mask_walsh_involution (f : Mask16 → ℝ) (s : Mask16) :
    realMaskWalsh (realMaskWalsh f) s = 65536 * f s := by
  classical
  unfold realMaskWalsh
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : Mask16, f x * (∑ y : Mask16,
        (maskWalshSign x y : ℝ)*(maskWalshSign y s : ℝ)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      have he (x : Mask16) : (∑ y : Mask16,
          (maskWalshSign x y : ℝ)*(maskWalshSign y s : ℝ)) =
          if x = s then 65536 else 0 := by
        calc
          _ = ∑ y : Mask16, (maskWalshSign x y : ℝ)*(maskWalshSign s y : ℝ) := by
            apply Finset.sum_congr rfl
            intro y _
            rw [maskSign_symm y s]
          _ = _ := maskSign_orthogonality x s
      simp_rw [he,mul_ite,mul_zero]
      rw [Finset.sum_eq_single s]
      · simp; ring
      · intro x _ hx
        simp [hx]
      · simp

theorem annihilator_law_walsh (H : Finset Mask16) (s : Mask16) :
    realMaskWalsh (annihilatorLaw H) s = freqIndicator H s := by
  unfold annihilatorLaw
  have he : realMaskWalsh (fun x => realMaskWalsh (freqIndicator H) x / 65536) s =
      realMaskWalsh (realMaskWalsh (freqIndicator H)) s / 65536 := by
    unfold realMaskWalsh
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he,real_mask_walsh_involution]
  ring

theorem annihilator_law_total (H : Finset Mask16) (hH : XorSpace H) :
    ∑ x, annihilatorLaw H x = 1 := by
  rw [← realMaskWalsh_zero, annihilator_law_walsh]
  change (if (0 : Mask16) ∈ H then (1 : ℝ) else 0) = 1
  rw [if_pos hH.1]

theorem annihilator_law_collision (H : Finset Mask16) :
    ∑ x, (annihilatorLaw H x)^2 = (H.card : ℝ)/65536 := by
  have h := realMaskWalsh_pairing (annihilatorLaw H) (annihilatorLaw H)
  simp_rw [annihilator_law_walsh] at h
  have hi (s : Mask16) : freqIndicator H s * freqIndicator H s =
      if s ∈ H then (1:ℝ) else 0 := by
    by_cases hs : s ∈ H <;> simp [freqIndicator,hs]
  simp_rw [hi] at h
  rw [← Finset.sum_filter] at h
  simp at h
  simp_rw [← pow_two] at h
  linarith

def avoidsRankBall (k : ℕ) (H : Finset Mask16) : Prop :=
  ∀ s ∈ H, s ≠ 0 → s ∉ bvRankBall pureBV k

theorem annihilator_law_shadow (k : ℕ) (H : Finset Mask16)
    (hH : avoidsRankBall k H) : shadowVanish k (annihilatorLaw H) := by
  intro s hs hne
  rw [annihilator_law_walsh]
  have hn : s ∉ H := fun h => hH s h hne hs
  simp [freqIndicator,hn]

def spanMaskList : List (BitVec 16) → List (BitVec 16)
  | [] => [0]
  | b::bs => let s := spanMaskList bs; s ++ s.map (fun x => x ^^^ b)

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

end Nightfall.GEv6
