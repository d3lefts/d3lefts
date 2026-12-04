import GEMaskWalshCore
import GEWalshRealization
import GEWalshCollision

/-! The concrete probability-law collision and entropy bounds for order
four. Directly use the realized integer bit-mask Walsh transform, cast
to reals. This avoids accidentally using BitVec's modular addition
instead of binary XOR. -/
namespace Nightfall.GEv6
open Finset Real

theorem maskSign_orthogonality (x y : Mask16) :
    (∑ s : Mask16, (maskWalshSign x s : ℝ)*(maskWalshSign y s : ℝ)) =
      if x=y then 65536 else 0 := by
  classical
  have he (s : Mask16) :
      (maskWalshSign x s : ℝ)*(maskWalshSign y s : ℝ) =
        (maskWalshSign s (x ^^^ y) : ℝ) := by
    rw [maskSign_symm s,maskWalshSign_xor,Int.cast_mul]
  simp_rw [he]
  by_cases h : x=y
  · subst y
    rw [if_pos rfl,BitVec.xor_self]
    have hz (s : Mask16) : maskWalshSign s (0 : Mask16) = 1 :=
      (maskSign_symm s 0).trans (maskSign_zero s)
    have hs : (∑ s : Mask16, (maskWalshSign s (0 : Mask16) : ℝ)) =
        ∑ _s : Mask16, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hz,Int.cast_one]
    exact hs.trans (by norm_num [mask16_card])
  · have hn : x ^^^ y ≠ 0 := fun hz => h (BitVec.xor_eq_zero_iff.mp hz)
    rw [if_neg h,maskSign_sum _ hn]

theorem real_mask_walsh_int_cast (c : Fin 5) (s : Mask16) :
    realMaskWalsh (fun x => (maskCertificate c x : ℝ)) s =
      (walshCertExpected c.val (orbitIndex s) : ℝ) := by
  have h := congrArg (fun n : ℤ => (n : ℝ)) (all_five_walsh_realized c s)
  simpa [realMaskWalsh,maskWalsh,Int.cast_sum,Int.cast_mul] using h

theorem realMaskWalsh_pairing (F q : Mask16 → ℝ) :
    (∑ s, realMaskWalsh F s * realMaskWalsh q s) =
      65536 * ∑ x, F x*q x := by
  classical
  calc
    _ = ∑ s : Mask16, ∑ x : Mask16, ∑ y : Mask16,
      (F x*q y)*((maskWalshSign x s : ℝ)*(maskWalshSign y s : ℝ)) := by
      apply Finset.sum_congr rfl
      intro s _
      unfold realMaskWalsh
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ x : Mask16, ∑ y : Mask16, (F x*q y)*
      (∑ s : Mask16, (maskWalshSign x s : ℝ)*(maskWalshSign y s : ℝ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [maskSign_orthogonality,mul_ite,mul_zero]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single x]
      · simp; ring
      · intro y _ hy
        simp [Ne.symm hy]
      · simp

noncomputable def maskAutocorrelation (p : Mask16 → ℝ) (d : Mask16) : ℝ :=
  ∑ x, p x*p (x ^^^ d)

theorem mask_autocorr_zero (p : Mask16 → ℝ) :
    maskAutocorrelation p 0 = ∑ x, (p x)^2 := by
  simp [maskAutocorrelation,pow_two]

theorem mask_autocorr_nonnegative (p : Mask16 → ℝ) (hp : ∀ x, 0 ≤ p x)
    (d : Mask16) : 0 ≤ maskAutocorrelation p d :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hp (x ^^^ d))

theorem mask_autocorr_walsh (p : Mask16 → ℝ) (s : Mask16) :
    realMaskWalsh (maskAutocorrelation p) s = (realMaskWalsh p s)^2 := by
  classical
  unfold realMaskWalsh maskAutocorrelation
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  have he := Equiv.sum_comp (maskXorEquiv x)
    (fun d => p x*p (x ^^^ d)*(maskWalshSign d s : ℝ))
  rw [← he]
  apply Finset.sum_congr rfl
  intro d _
  change p x*p (x ^^^ (x ^^^ d))*(maskWalshSign (x ^^^ d) s : ℝ) =
    (p x*(maskWalshSign x s : ℝ))*(p d*(maskWalshSign d s : ℝ))
  rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor,maskWalshSign_xor,Int.cast_mul]
  ring

theorem mask_rank_zero_mem (k : ℕ) : (0 : Mask16) ∈ bvRankBall pureBV k := by
  rw [order_four_rank_realization]
  have h : maskRank (0:Mask16) = 0 := by decide
  omega

theorem concrete_mask_collision (p F : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hF : ∀ x, 0 ≤ F x) (hF0 : 0 < F 0)
    (k : ℕ) (hv : shadowVanish k p)
    (hcert : ∀ s, s ∉ bvRankBall pureBV k → realMaskWalsh F s ≤ 0) :
    (∑ x, (p x)^2) ≤ realMaskWalsh F 0/(65536*F 0) := by
  have hlow : 65536*F 0*(∑ x, (p x)^2) ≤
      ∑ s, realMaskWalsh F s * realMaskWalsh (maskAutocorrelation p) s := by
    rw [realMaskWalsh_pairing,← mask_autocorr_zero, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.single_le_sum (fun s _ =>
      mul_nonneg (hF s) (mask_autocorr_nonnegative p hp s)) (mem_univ 0)
  have h0 : realMaskWalsh (maskAutocorrelation p) 0 = 1 := by
    rw [mask_autocorr_walsh,realMaskWalsh_zero,hp1,one_pow]
  have hq (s : Mask16) : 0 ≤ realMaskWalsh (maskAutocorrelation p) s := by
    rw [mask_autocorr_walsh]; exact sq_nonneg _
  have hz (s : Mask16) (hs : s ∈ bvRankBall pureBV k) (hn : s ≠ 0) :
      realMaskWalsh (maskAutocorrelation p) s = 0 := by
    rw [mask_autocorr_walsh,hv s hs hn]; norm_num
  exact collision_cap _ _ _ _ _ (by norm_num) hF0 hlow
    (collision_pairing_bound _ _ _ 0 (mask_rank_zero_mem k) h0 hz hcert hq)

theorem primal3_weight_nonnegative (i : Fin 30) : 0 ≤ walshCertWeight 0 i.val := by
  fin_cases i <;> decide

theorem primal4_weight_nonnegative (i : Fin 30) : 0 ≤ walshCertWeight 1 i.val := by
  fin_cases i <;> decide

theorem primal3_sign_checked (i : Fin 30) :
    3 < orbitRank i.val → walshCertExpected 0 i.val ≤ 0 := by
  fin_cases i <;> decide

theorem primal4_sign_checked (i : Fin 30) :
    4 < orbitRank i.val → walshCertExpected 1 i.val ≤ 0 := by
  fin_cases i <;> decide

/- Actual locality-three collision bound for every feasible (possibly
nonuniform) hidden law; no linear-shadow assumption. -/
set_option maxRecDepth 10000 in
theorem order_four_shadow3_collision (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hv : shadowVanish 3 p) :
    (∑ x, (p x)^2) ≤ 1/512 := by
  let F : Mask16 → ℝ := fun x => (maskCertificate 0 x : ℝ)
  have hF : ∀ x, 0 ≤ F x := by
    intro x
    change (0 : ℝ) ≤ (walshCertWeight 0 (orbitIndex x) : ℝ)
    exact_mod_cast primal3_weight_nonnegative ⟨orbitIndex x,orbit_index_bound x⟩
  have h0 : F 0 = 15552 := by norm_num [F,maskCertificate,walshCertWeight,show orbitIndex (0:Mask16)=0 by decide]
  have hhat : realMaskWalsh F 0 = 1990656 := by
    rw [show realMaskWalsh F 0 = _ from real_mask_walsh_int_cast 0 0]
    norm_num [walshCertExpected,show orbitIndex (0:Mask16)=0 by decide]
  have hs (s : Mask16) (hn : s ∉ bvRankBall pureBV 3) : realMaskWalsh F s ≤ 0 := by
    rw [show realMaskWalsh F s = _ from real_mask_walsh_int_cast 0 s]
    have hnot : ¬ maskRank s ≤ 3 := by
      rw [order_four_rank_realization 3 s] at hn
      exact hn
    have hr : 3 < maskRank s := lt_of_not_ge hnot
    change 3 < orbitRank (orbitIndex s) at hr
    change (walshCertExpected 0 (orbitIndex s) : ℝ) ≤ 0
    exact_mod_cast primal3_sign_checked ⟨orbitIndex s,orbit_index_bound s⟩ hr
  have h := concrete_mask_collision p F hp hp1 hF (by rw [h0]; norm_num) 3 hv hs
  rw [h0,hhat] at h
  norm_num at h ⊢
  exact h

/- Actual locality-four collision bound for arbitrary feasible laws. -/
set_option maxRecDepth 10000 in
theorem order_four_shadow4_collision (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hv : shadowVanish 4 p) :
    (∑ x, (p x)^2) ≤ 5/41984 := by
  let F : Mask16 → ℝ := fun x => (maskCertificate 1 x : ℝ)
  have hF : ∀ x, 0 ≤ F x := by
    intro x
    change (0 : ℝ) ≤ (walshCertWeight 1 (orbitIndex x) : ℝ)
    exact_mod_cast primal4_weight_nonnegative ⟨orbitIndex x,orbit_index_bound x⟩
  have h0 : F 0 = 53136 := by norm_num [F,maskCertificate,walshCertWeight,show orbitIndex (0:Mask16)=0 by decide]
  have hhat : realMaskWalsh F 0 = 414720 := by
    rw [show realMaskWalsh F 0 = _ from real_mask_walsh_int_cast 1 0]
    norm_num [walshCertExpected,show orbitIndex (0:Mask16)=0 by decide]
  have hs (s : Mask16) (hn : s ∉ bvRankBall pureBV 4) : realMaskWalsh F s ≤ 0 := by
    rw [show realMaskWalsh F s = _ from real_mask_walsh_int_cast 1 s]
    have hnot : ¬ maskRank s ≤ 4 := by
      rw [order_four_rank_realization 4 s] at hn
      exact hn
    have hr : 4 < maskRank s := lt_of_not_ge hnot
    change 4 < orbitRank (orbitIndex s) at hr
    change (walshCertExpected 1 (orbitIndex s) : ℝ) ≤ 0
    exact_mod_cast primal4_sign_checked ⟨orbitIndex s,orbit_index_bound s⟩ hr
  have h := concrete_mask_collision p F hp hp1 hF (by rw [h0]; norm_num) 4 hv hs
  rw [h0,hhat] at h
  norm_num at h ⊢
  exact h

end Nightfall.GEv6
