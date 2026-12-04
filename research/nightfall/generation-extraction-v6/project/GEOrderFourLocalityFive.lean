import GEOrderFourAmbientOptimum
import GEAnnihilatorWitnesses
import GEWalshSeedData

/-! Section 11 locality-five model transfer. The analytic atom bound below
requires an actual checked subspace contained in the rank ball. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.Route1Polylog

/-- Averaging against the positive annihilator kernel of any XOR subspace
contained in the tested rank ball bounds each atom of every feasible law. -/
theorem shadow_atom_le_inv_subspace_card (k : ℕ) (q : Mask16 → ℝ)
    (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1) (hv : shadowVanish k q)
    (H : Finset Mask16) (hH : XorSpace H) (hball : H ⊆ bvRankBall pureBV k)
    (a : Mask16) : q a ≤ 1 / (H.card : ℝ) := by
  classical
  let F : Mask16 → ℝ := fun x => realMaskWalsh (freqIndicator H) (a ^^^ x)
  have hF (x : Mask16) : 0 ≤ F x := by
    have hn := annihilator_law_nonnegative H hH (a ^^^ x)
    unfold annihilatorLaw at hn
    have hp := (le_div_iff₀ (by norm_num : (0 : ℝ) < 65536)).mp hn
    simpa using hp
  have hFa : F a = H.card := by
    dsimp [F]
    rw [BitVec.xor_self]
    apply freq_walsh_card_of_no_flip
    intro v _
    exact (maskSign_symm v (0 : Mask16)).trans (maskSign_zero v)
  have hswap :
      (∑ x, q x * F x) =
        ∑ s : Mask16, freqIndicator H s * (maskWalshSign s a : ℝ) * realMaskWalsh q s := by
    calc
      _ = ∑ x : Mask16, ∑ s : Mask16, freqIndicator H s *
          (maskWalshSign s a : ℝ) * (q x * (maskWalshSign x s : ℝ)) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [F, realMaskWalsh]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [maskSign_symm s (a ^^^ x), maskWalshSign_xor, Int.cast_mul,
          maskSign_symm a s]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [realMaskWalsh, Finset.mul_sum]
  have hmass : (∑ x, q x * F x) = 1 := by
    rw [hswap, Finset.sum_eq_single (0 : Mask16)]
    · rw [realMaskWalsh_zero, h1, maskSign_zero]
      have hf : freqIndicator H (0 : Mask16) = 1 := by
        unfold freqIndicator
        rw [if_pos hH.1]
      rw [hf]
      norm_num
    · intro s _ hs
      by_cases hm : s ∈ H
      · simp [hv s (hball hm) hs]
      · simp [freqIndicator, hm]
    · simp
  have hle : q a * F a ≤ ∑ x, q x * F x :=
    Finset.single_le_sum (fun x _ => mul_nonneg (hq x) (hF x)) (Finset.mem_univ a)
  rw [hFa, hmass] at hle
  have hc : 0 < (H.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨0, hH.1⟩ : 0 < H.card)
  exact (le_div_iff₀ hc).mpr hle

theorem orderFour_locality5_shadow_entropy_of_subspace
    (H : Finset Mask16) (hH : XorSpace H) (hball : H ⊆ bvRankBall pureBV 5)
    (hc : H.card = 16384) (q : Mask16 → ℝ) (hq : ∀ x, 0 ≤ q x)
    (h1 : ∑ x, q x = 1) (hv : shadowVanish 5 q) :
    14 * Real.log 2 ≤ entropy q := by
  have hlog : Real.log (16384 : ℝ) = 14 * Real.log 2 := by
    rw [show (16384 : ℝ) = 2^14 by norm_num, Real.log_pow]
    norm_num
  have hterm (x : Mask16) :
      q x * Real.log (16384 : ℝ) ≤ Real.negMulLog (q x) := by
    by_cases hz : q x = 0
    · simp [hz]
    have hqpos := lt_of_le_of_ne (hq x) (Ne.symm hz)
    have h := shadow_atom_le_inv_subspace_card 5 q hq h1 hv H hH hball x
    rw [hc] at h
    have hl : Real.log (q x) ≤ Real.log (1 / (16384 : ℝ)) :=
      Real.log_le_log hqpos (by simpa using h)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hl
    have hm := mul_le_mul_of_nonneg_left (neg_le_neg hl) (hq x)
    unfold Real.negMulLog
    nlinarith only [hm]
  rw [← hlog]
  unfold entropy
  calc
    _ = ∑ x, q x * Real.log (16384 : ℝ) := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun x _ => hterm x)

/-- The manuscript's explicit locality-five annihilator is a feasible
law on the actual 81 coordinates, with exact Wyner cost 14 bits. -/
theorem orderFour_locality5_wyner_attainment :
    ∃ p : (OrderFourCoord → Bool) → ℝ,
      (∀ w, 0 ≤ p w) ∧ (∑ w, p w = 1) ∧
      orderFourAmbientMatch 5 p ∧ wynerCI p = 14 * Real.log 2 := by
  let H := (spanMaskList locality5Basis).toFinset
  have hH : XorSpace H := spanMask_space _
  have hc : H.card = 4 := locality5_witness_checked.1
  have ha : avoidsRankBall 5 H := spanMask_avoids _ _ locality5_witness_checked.2
  let q := annihilatorLaw H
  have hq : ∀ x, 0 ≤ q x := annihilator_law_nonnegative H hH
  have h1 : ∑ x, q x = 1 := annihilator_law_total H hH
  refine ⟨orderFourCodePush q, orderFour_code_push_nonnegative q hq,
    (orderFour_code_push_total q).trans h1,
    orderFour_walsh_implies_encoded_match 5 q h1 (annihilator_law_shadow 5 H ha), ?_⟩
  rw [orderFour_code_push_wyner_eq_entropy q hq h1]
  change entropy (annihilatorLaw H) = _
  have hlog : Real.log (16384 : ℝ) = 14 * Real.log 2 := by
    rw [show (16384 : ℝ) = 2^14 by norm_num, Real.log_pow]
    norm_num
  rw [annihilator_law_entropy H hH, hc]
  norm_num at hlog ⊢ <;> exact hlog

theorem orderFour_locality5_wyner_lower_of_subspace
    (H : Finset Mask16) (hH : XorSpace H) (hball : H ⊆ bvRankBall pureBV 5)
    (hc : H.card = 16384) (p : (OrderFourCoord → Bool) → ℝ)
    (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1) (hm : orderFourAmbientMatch 5 p) :
    14 * Real.log 2 ≤ wynerCI p := by
  obtain ⟨q, hq, hq1, _, hv, he⟩ := orderFour_ambient_shadow_reduce 5 p (by decide) hp h1 hm
  rw [he]
  exact orderFour_locality5_shadow_entropy_of_subspace H hH hball hc q hq hq1 hv

/- The rank-six orbit has only 24 entries. Check its closure under the
eleven certified orbit generators rather than rechecking 65536 masks. -/
private theorem locality5_rank6_seed_closed_checked :
    (List.range 11).all (fun g => (walshSeedList 29).all (fun x =>
      decide (orbitGenerator g x ∈ walshSeedList 29))) = true := by
  decide

private theorem locality5_rank6_seed_closed (g : ℕ) (hg : g < 11) (x : Mask16)
    (hx : x ∈ walshSeedList 29) : orbitGenerator g x ∈ walshSeedList 29 := by
  have hg' := List.all_eq_true.mp locality5_rank6_seed_closed_checked g (List.mem_range.mpr hg)
  exact of_decide_eq_true (List.all_eq_true.mp hg' x hx)

private theorem locality5_rank6_in_seed (x : Mask16) (hx : 5 < maskRank x) :
    x ∈ walshSeedList 29 := by
  have hi' (i : Fin 30) : 5 < orbitRank i.val → i.val = 29 := by
    fin_cases i <;> decide
  have hi : orbitIndex x = 29 := hi' ⟨orbitIndex x, orbit_index_bound x⟩ hx
  have hP (g : ℕ) (hg : g < 11) (y : Mask16) :
      y ∈ walshSeedList 29 ↔ orbitGenerator g y ∈ walshSeedList 29 := by
    constructor
    · exact locality5_rank6_seed_closed g hg y
    · intro hy
      have hh := locality5_rank6_seed_closed g hg (orbitGenerator g y) hy
      rw [orbitGenerator_involutive g hg] at hh
      exact hh
  have ht := orbit_parent_transport orbitIndex orbitDistance orbitParent orbitRepresentative
    orbitGenerator orbit_root orbit_parent_facts (fun y => y ∈ walshSeedList 29) hP x
  apply ht.mpr
  rw [hi]
  decide

private theorem locality5_rank6_seed_low_bits_checked :
    (walshSeedList 29).all (fun x =>
      decide (x.getLsbD 0 ≠ false ∨ x.getLsbD 1 ≠ false)) = true := by
  decide

private def locality5ZeroTail : BitVec 14 ↪ Mask16 where
  toFun := fun x => x ++ (0 : BitVec 2)
  inj' := by
    intro x y h
    change x ++ (0 : BitVec 2) = y ++ (0 : BitVec 2) at h
    have hh := congrArg (BitVec.extractLsb' 2 14) h
    simpa only [BitVec.extractLsb'_append_eq_left] using hh

def locality5TestSpace : Finset Mask16 :=
  Finset.univ.map locality5ZeroTail

theorem locality5_test_space_mem (x : Mask16) :
    x ∈ locality5TestSpace ↔ x.getLsbD 0 = false ∧ x.getLsbD 1 = false := by
  constructor
  · intro hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    change ((y ++ (0 : BitVec 2)).getLsbD 0 = false) ∧
      ((y ++ (0 : BitVec 2)).getLsbD 1 = false)
    constructor
    · rw [BitVec.getLsbD_append, if_pos (by decide : (0 : ℕ) < 2)] <;> decide
    · rw [BitVec.getLsbD_append, if_pos (by decide : (1 : ℕ) < 2)] <;> decide
  · rintro ⟨h0, h1⟩
    apply Finset.mem_map.mpr
    refine ⟨BitVec.extractLsb' 2 14 x, Finset.mem_univ _, ?_⟩
    change BitVec.extractLsb' 2 14 x ++ (0 : BitVec 2) = x
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h : i < 2
    · rw [if_pos h]
      interval_cases i
      · change false = x.getLsbD 0
        exact h0.symm
      · change false = x.getLsbD 1
        exact h1.symm
    · rw [if_neg h, BitVec.getLsbD_extractLsb']
      have hh : i - 2 < 14 := by omega
      have he : 2 + (i - 2) = i := by omega
      simp [hh, he]

theorem locality5_test_space_xor : XorSpace locality5TestSpace := by
  refine ⟨(locality5_test_space_mem 0).mpr (by decide), ?_⟩
  intro x hx y hy
  obtain ⟨hx0, hx1⟩ := (locality5_test_space_mem x).mp hx
  obtain ⟨hy0, hy1⟩ := (locality5_test_space_mem y).mp hy
  apply (locality5_test_space_mem (x ^^^ y)).mpr
  constructor
  · rw [BitVec.getLsbD_xor, hx0, hy0] <;> decide
  · rw [BitVec.getLsbD_xor, hx1, hy1] <;> decide

theorem locality5_test_space_card : locality5TestSpace.card = 16384 := by
  rw [locality5TestSpace, Finset.card_map, Finset.card_univ,
    Fintype.card_congr (BitVec.equivFin (m := 14)).toEquiv, Fintype.card_fin] <;> decide

set_option maxRecDepth 20000 in
theorem locality5_test_space_rank_le (x : Mask16) (hx : x ∈ locality5TestSpace) :
    maskRank x ≤ 5 := by
  by_contra! h
  have hm := locality5_rank6_in_seed x h
  have hk : x.getLsbD 0 ≠ false ∨ x.getLsbD 1 ≠ false :=
    of_decide_eq_true (List.all_eq_true.mp locality5_rank6_seed_low_bits_checked x hm)
  obtain ⟨h0, h1⟩ := (locality5_test_space_mem x).mp hx
  exact hk.elim (fun hn => hn h0) (fun hn => hn h1)

section RankBallBridge
-- This proof converts by a theorem, not by evaluating the large finite sets.
attribute [local irreducible] locality5TestSpace bvRankBall

theorem locality5_test_space_in_ball : locality5TestSpace ⊆ bvRankBall pureBV 5 := by
  intro x hx
  have hm : maskRank x ≤ 5 := locality5_test_space_rank_le x hx
  exact (order_four_rank_realization 5 x).mpr hm
end RankBallBridge

/-- Full locality-five optimum on the original 81-coordinate marginal
model, including a witness and a lower bound against arbitrary laws. -/
theorem orderFour_locality5_wyner_optimum :
    (∃ p : (OrderFourCoord → Bool) → ℝ,
      (∀ w, 0 ≤ p w) ∧ (∑ w, p w = 1) ∧
      orderFourAmbientMatch 5 p ∧ wynerCI p = 14 * Real.log 2) ∧
    (∀ p : (OrderFourCoord → Bool) → ℝ,
      (∀ w, 0 ≤ p w) → (∑ w, p w = 1) → orderFourAmbientMatch 5 p →
      14 * Real.log 2 ≤ wynerCI p) :=
  ⟨orderFour_locality5_wyner_attainment,
    orderFour_locality5_wyner_lower_of_subspace locality5TestSpace
      locality5_test_space_xor locality5_test_space_in_ball locality5_test_space_card⟩

/-- The infimum is attained and equals exactly fourteen bits (in nats). -/
theorem orderFour_locality5_wyner_infimum :
    sInf {v : ℝ | ∃ p : (OrderFourCoord → Bool) → ℝ,
      (∀ w, 0 ≤ p w) ∧ (∑ w, p w = 1) ∧ orderFourAmbientMatch 5 p ∧ wynerCI p = v}
      = 14 * Real.log 2 := by
  have hmin : IsLeast {v : ℝ | ∃ p : (OrderFourCoord → Bool) → ℝ,
      (∀ w, 0 ≤ p w) ∧ (∑ w, p w = 1) ∧ orderFourAmbientMatch 5 p ∧ wynerCI p = v}
      (14 * Real.log 2) := by
    refine ⟨orderFour_locality5_wyner_optimum.1, ?_⟩
    rintro v ⟨p, hp, h1, hm, rfl⟩
    exact orderFour_locality5_wyner_optimum.2 p hp h1 hm
  exact hmin.csInf_eq

end Nightfall.GEv6
