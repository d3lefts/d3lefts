import GEShadowOptima
import GEOrderFourAmbientOptimum

/-! Exact affine-law interpretation of the rank-ball annihilator model. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.Route1Polylog

noncomputable def uniformXorLaw (U : Finset Mask16) (x : Mask16) : ℝ :=
  if x ∈ U then 1 / (U.card : ℝ) else 0

noncomputable def orthogonalXorSpace (U : Finset Mask16) : Finset Mask16 := by
  classical
  exact univ.filter (fun s => ∀ x ∈ U, maskWalshSign x s = 1)

theorem mem_orthogonal_xor_space (U : Finset Mask16) (s : Mask16) :
    s ∈ orthogonalXorSpace U ↔ ∀ x ∈ U, maskWalshSign x s = 1 := by
  classical
  simp [orthogonalXorSpace]

theorem orthogonal_xor_space (U : Finset Mask16) : XorSpace (orthogonalXorSpace U) := by
  refine ⟨(mem_orthogonal_xor_space U 0).mpr ?_, ?_⟩
  · intro x _
    rw [maskSign_symm x 0, maskSign_zero]
  · intro a ha b hb
    apply (mem_orthogonal_xor_space U (a ^^^ b)).mpr
    intro x hx
    have ha' := (mem_orthogonal_xor_space U a).mp ha x hx
    have hb' := (mem_orthogonal_xor_space U b).mp hb x hx
    rw [maskSign_symm x (a ^^^ b), maskWalshSign_xor, maskSign_symm a x,
      maskSign_symm b x, ha', hb']
    norm_num

theorem uniform_xor_walsh (U : Finset Mask16) (hU : XorSpace U) (s : Mask16) :
    realMaskWalsh (uniformXorLaw U) s = freqIndicator (orthogonalXorSpace U) s := by
  classical
  have hc : (U.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr ⟨0, hU.1⟩) : U.card ≠ 0)
  have hscale : realMaskWalsh (uniformXorLaw U) s =
      realMaskWalsh (freqIndicator U) s / (U.card : ℝ) := by
    unfold realMaskWalsh
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ U
    · simp [uniformXorLaw, freqIndicator, hx] <;> ring
    · simp [uniformXorLaw, freqIndicator, hx]
  rw [hscale]
  by_cases hs : s ∈ orthogonalXorSpace U
  · rw [freq_walsh_card_of_no_flip U s ((mem_orthogonal_xor_space U s).mp hs)]
    simp [freqIndicator, hs, hc]
  · have hn : ¬ ∀ x ∈ U, maskWalshSign x s = 1 :=
      fun h => hs ((mem_orthogonal_xor_space U s).mpr h)
    push_neg at hn
    obtain ⟨x, hx, hs'⟩ := hn
    have hf : maskWalshSign x s = -1 := by
      unfold maskWalshSign at hs' ⊢
      cases hxs : maskParity x s <;> simp_all
    rw [freq_walsh_zero_of_flip U hU s x hx hf]
    simp [freqIndicator, hs]

theorem uniform_xor_is_annihilator (U : Finset Mask16) (hU : XorSpace U) :
    uniformXorLaw U = annihilatorLaw (orthogonalXorSpace U) := by
  funext x
  have hfun : realMaskWalsh (uniformXorLaw U) = freqIndicator (orthogonalXorSpace U) :=
    funext (uniform_xor_walsh U hU)
  unfold annihilatorLaw
  rw [← hfun, real_mask_walsh_involution]
  ring

theorem annihilator_is_uniform_xor (H : Finset Mask16) (hH : XorSpace H) :
    annihilatorLaw H = uniformXorLaw (orthogonalXorSpace H) := by
  classical
  let U := orthogonalXorSpace H
  have ha (x : Mask16) : annihilatorLaw H x =
      if x ∈ U then (H.card : ℝ) / 65536 else 0 := by
    by_cases hx : x ∈ U
    · rw [if_pos hx, annihilatorLaw,
        freq_walsh_card_of_no_flip H x ((mem_orthogonal_xor_space H x).mp hx)]
    · have hn : ¬ ∀ v ∈ H, maskWalshSign v x = 1 :=
        fun h => hx ((mem_orthogonal_xor_space H x).mpr h)
      push_neg at hn
      obtain ⟨v, hv, hv'⟩ := hn
      have hf : maskWalshSign v x = -1 := by
        unfold maskWalshSign at hv' ⊢
        cases h : maskParity v x <;> simp_all
      rw [if_neg hx, annihilatorLaw, freq_walsh_zero_of_flip H hH x v hv hf, zero_div]
  have ht := annihilator_law_total H hH
  simp_rw [ha] at ht
  rw [← Finset.sum_filter] at ht
  have htt : (U.card : ℝ) * ((H.card : ℝ) / 65536) = 1 := by simpa using ht
  have hc : 0 < (U.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨0, (orthogonal_xor_space H).1⟩ : 0 < U.card)
  have hc' : (H.card : ℝ) / 65536 = 1 / (U.card : ℝ) :=
    (eq_div_iff hc.ne').mpr (by rw [mul_comm]; exact htt)
  funext x
  rw [ha, hc']
  rfl

noncomputable def xorTranslateLaw (a : Mask16) (p : Mask16 → ℝ) : Mask16 → ℝ :=
  fun x => p (a ^^^ x)

theorem entropy_xor_translate (a : Mask16) (p : Mask16 → ℝ) :
    entropy (xorTranslateLaw a p) = entropy p := by
  unfold entropy xorTranslateLaw
  exact Equiv.sum_comp (maskXorEquiv a) (fun x => Real.negMulLog (p x))

theorem walsh_xor_translate (a : Mask16) (p : Mask16 → ℝ) (s : Mask16) :
    realMaskWalsh (xorTranslateLaw a p) s =
      (maskWalshSign a s : ℝ) * realMaskWalsh p s := by
  unfold xorTranslateLaw realMaskWalsh
  have he := Equiv.sum_comp (maskXorEquiv a)
    (fun x => p (a ^^^ x) * (maskWalshSign x s : ℝ))
  change (∑ x : Mask16, p (a ^^^ (a ^^^ x)) * (maskWalshSign (a ^^^ x) s : ℝ)) =
    ∑ x : Mask16, p (a ^^^ x) * (maskWalshSign x s : ℝ) at he
  simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at he
  rw [← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [maskWalshSign_xor, Int.cast_mul]
  ring

theorem shadow_uniform_affine_iff (k : ℕ) (a : Mask16) (U : Finset Mask16)
    (hU : XorSpace U) :
    shadowVanish k (xorTranslateLaw a (uniformXorLaw U)) ↔
      avoidsRankBall k (orthogonalXorSpace U) := by
  constructor
  · intro h s hs hn hb
    have hz := h s hb hn
    rw [walsh_xor_translate, uniform_xor_walsh U hU, freqIndicator, if_pos hs, mul_one] at hz
    unfold maskWalshSign at hz
    split at hz <;> norm_num at hz
  · intro ha s hs hn
    rw [walsh_xor_translate, uniform_xor_walsh U hU, freqIndicator,
      if_neg (fun h => ha s h hn hs), mul_zero]

def IsUniformAffineLaw (p : Mask16 → ℝ) : Prop :=
  ∃ a : Mask16, ∃ U : Finset Mask16, XorSpace U ∧
    p = xorTranslateLaw a (uniformXorLaw U)

/-- The ten-bit locality-three bound and its attainment apply to all
uniform affine laws, not merely the unshifted inverse-transform model. -/
theorem locality3_uniform_affine_entropy_optimum :
    (∃ p : Mask16 → ℝ, IsUniformAffineLaw p ∧ shadowVanish 3 p ∧
      entropy p = 10 * Real.log 2) ∧
    (∀ p : Mask16 → ℝ, IsUniformAffineLaw p → shadowVanish 3 p →
      10 * Real.log 2 ≤ entropy p) := by
  obtain ⟨⟨H, hH, hb, he⟩, hlo⟩ := locality3_linear_shadow_entropy
  refine ⟨⟨annihilatorLaw H, ?_, annihilator_law_shadow 3 H hb, he⟩, ?_⟩
  · refine ⟨0, orthogonalXorSpace H, orthogonal_xor_space H, ?_⟩
    rw [annihilator_is_uniform_xor H hH, xorTranslateLaw] <;> simp [BitVec.zero_xor]
  · rintro p ⟨a, U, hU, rfl⟩ hs
    have ha := (shadow_uniform_affine_iff 3 a U hU).mp hs
    rw [entropy_xor_translate, uniform_xor_is_annihilator U hU]
    exact hlo _ (orthogonal_xor_space U) ha

/-- Among the feasible uniform affine laws, equality is exactly the
maximal, six-dimensional orthogonal space case. -/
theorem locality3_uniform_affine_entropy_equality (a : Mask16) (U : Finset Mask16)
    (hU : XorSpace U) (hs : shadowVanish 3 (xorTranslateLaw a (uniformXorLaw U))) :
    entropy (xorTranslateLaw a (uniformXorLaw U)) = 10 * Real.log 2 ↔
      (orthogonalXorSpace U).card = 64 := by
  let H := orthogonalXorSpace U
  have hH : XorSpace H := orthogonal_xor_space U
  have hb : avoidsRankBall 3 H := (shadow_uniform_affine_iff 3 a U hU).mp hs
  have hmax : H.card ≤ 64 := shadow3_card_le_64 H hH hb
  have hc : 0 < (H.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨0, hH.1⟩ : 0 < H.card)
  have hlog : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = 2^10 by norm_num, Real.log_pow]
    norm_num
  rw [entropy_xor_translate, uniform_xor_is_annihilator U hU, ← hlog,
    annihilator_law_entropy _ hH]
  change Real.log (65536 / (H.card : ℝ)) = Real.log 1024 ↔ H.card = 64
  constructor
  · intro he
    by_contra hn
    have hl : (H.card : ℝ) < 64 := by exact_mod_cast (lt_of_le_of_ne hmax hn)
    have hq : (1024 : ℝ) < 65536 / (H.card : ℝ) :=
      (lt_div_iff₀ hc).mpr (by linarith)
    exact (ne_of_gt (Real.log_lt_log (by norm_num) hq)) he
  · intro he
    rw [he]
    norm_num

theorem uniform_affine_is_probability (p : Mask16 → ℝ) (hp : IsUniformAffineLaw p) :
    (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 := by
  obtain ⟨a, U, hU, rfl⟩ := hp
  rw [uniform_xor_is_annihilator U hU]
  let H := orthogonalXorSpace U
  have hH : XorSpace H := orthogonal_xor_space U
  refine ⟨fun x => annihilator_law_nonnegative H hH (a ^^^ x), ?_⟩
  unfold xorTranslateLaw
  calc
    _ = ∑ x, annihilatorLaw H x := Equiv.sum_comp (maskXorEquiv a) (annihilatorLaw H)
    _ = 1 := annihilator_law_total H hH

def IsEncodedUniformAffineLaw (p : (OrderFourCoord → Bool) → ℝ) : Prop :=
  ∃ q : Mask16 → ℝ, IsUniformAffineLaw q ∧ p = orderFourCodePush q

/-- The restricted optimum holds in the original coordinate-marginal
model and for the actual finite-latent Wyner objective. -/
theorem locality3_encoded_affine_wyner_optimum :
    (∃ p : (OrderFourCoord → Bool) → ℝ,
      IsEncodedUniformAffineLaw p ∧ orderFourAmbientMatch 3 p ∧
      wynerCI p = 10 * Real.log 2) ∧
    (∀ p : (OrderFourCoord → Bool) → ℝ,
      IsEncodedUniformAffineLaw p → orderFourAmbientMatch 3 p →
      10 * Real.log 2 ≤ wynerCI p) := by
  obtain ⟨⟨q, hq, hs, he⟩, hlo⟩ := locality3_uniform_affine_entropy_optimum
  obtain ⟨hq0, hq1⟩ := uniform_affine_is_probability q hq
  refine ⟨⟨orderFourCodePush q, ⟨q, hq, rfl⟩,
    orderFour_walsh_implies_encoded_match 3 q hq1 hs,
    (orderFour_code_push_wyner_eq_entropy q hq0 hq1).trans he⟩, ?_⟩
  rintro p ⟨m, hm, rfl⟩ hmatch
  obtain ⟨hm0, hm1⟩ := uniform_affine_is_probability m hm
  rw [orderFour_code_push_wyner_eq_entropy m hm0 hm1]
  exact hlo m hm (orderFour_encoded_match_walsh 3 m hmatch)

end Nightfall.GEv6
