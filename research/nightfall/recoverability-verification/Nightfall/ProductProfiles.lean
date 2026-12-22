import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators
namespace Nightfall.Recoverability

/-- The pure numerical product-profile condition, separate from any
    physical realization or trace-norm factorization. -/
def SortedProductProfile (m : ℕ) (w : ℕ → ℝ) : Prop :=
  ∃ q : ℕ → ℝ, (∀ i < m, 0 ≤ q i ∧ q i ≤ 1) ∧
    (∀ i, i+1 < m → q i ≤ q (i+1)) ∧
    ∀ i ≤ m, w i = ∏ j ∈ Finset.Ico i m, q j

def LogConcaveProfile (m : ℕ) (w : ℕ → ℝ) : Prop :=
  w m = 1 ∧ (∀ i ≤ m, 0 ≤ w i) ∧
    (∀ i < m, w i ≤ w (i+1)) ∧
    ∀ i, i+1 < m → w i * w (i+2) ≤ w (i+1)^2

theorem sorted_product_profile_iff (m : ℕ) (w : ℕ → ℝ) :
    SortedProductProfile m w ↔ LogConcaveProfile m w := by
  classical
  constructor
  · rintro ⟨q,hq,hs,hw⟩
    have hrec (i : ℕ) (hi : i < m) : w i = q i * w (i+1) := by
      rw [hw i hi.le,hw (i+1) (by omega),Finset.prod_eq_prod_Ico_succ_bot hi]
    have hn (i : ℕ) (hi : i ≤ m) : 0 ≤ w i := by
      rw [hw i hi]
      exact Finset.prod_nonneg fun j hj => (hq j (Finset.mem_Ico.mp hj).2).1
    refine ⟨by simp [hw m le_rfl],hn,?_,?_⟩
    · intro i hi
      rw [hrec i hi]
      exact mul_le_of_le_one_left (hn (i+1) (by omega)) (hq i hi).2
    · intro i hi
      calc
        w i * w (i+2) = q i * (w (i+1) * w (i+2)) := by
          rw [← mul_assoc,← hrec i (by omega)]
        _ ≤ q (i+1) * (w (i+1)*w (i+2)) :=
          mul_le_mul_of_nonneg_right (hs i hi) (mul_nonneg (hn _ (by omega)) (hn _ (by omega)))
        _ = w (i+1)^2 := by rw [← mul_left_comm,← hrec (i+1) hi]; ring
  · rintro ⟨hend,hn,hm,hl⟩
    let q := fun i : ℕ => if w (i+1) = 0 then 0 else w i / w (i+1)
    have hrec (i : ℕ) (hi : i < m) : w i = q i * w (i+1) := by
      by_cases h : w (i+1) = 0
      · have hz : w i = 0 := le_antisymm (h ▸ hm i hi) (hn i hi.le)
        simp [q,h,hz]
      · simp [q,h]
    have hp (i : ℕ) (hi : i < m) : 0 ≤ q i ∧ q i ≤ 1 := by
      by_cases h : w (i+1) = 0
      · simp [q,h]
      · have hpos : 0 < w (i+1) := lt_of_le_of_ne (hn _ (by omega)) (Ne.symm h)
        simp only [q,h,ite_false]
        exact ⟨div_nonneg (hn _ hi.le) hpos.le,(div_le_one hpos).mpr (hm i hi)⟩
    refine ⟨q,hp,?_,?_⟩
    · intro i hi
      by_cases hzero : w (i+1) = 0
      · simp [q,hzero]
      · have hpos : 0 < w (i+1) := lt_of_le_of_ne (hn _ hi.le) (Ne.symm hzero)
        have hpos2 : 0 < w (i+2) := hpos.trans_le (hm (i+1) hi)
        simp only [q,hzero,hpos2.ne',ite_false]
        apply (div_le_div_iff₀ hpos hpos2).mpr
        nlinarith [hl i hi]
    · have haux (k : ℕ) : ∀ i ≤ m, m-i = k → w i = ∏ j ∈ Finset.Ico i m, q j := by
        induction k with
        | zero =>
          intro i hi hd
          have he : i=m := by omega
          simp [he,hend]
        | succ k ih =>
          intro i hi hd
          have hlt : i<m := by omega
          rw [hrec i hlt,ih (i+1) (by omega) (by omega),
            Finset.prod_eq_prod_Ico_succ_bot hlt]
      intro i hi
      exact haux (m-i) i hi rfl

/-- Exact numerical singleton/pair factorization boundary for the
    three-block case. This theorem uses only the three budget maxima. -/
theorem split_three_profile_iff (y u v : ℝ)
    (hy : 0 ≤ y) (hyu : y ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (∃ a d c : ℝ, 0 ≤ a ∧ a ≤ d ∧ d ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
      y = a*c ∧ u = max a (d*c) ∧ v = max d c) ↔ y ≤ u*v := by
  constructor
  · rintro ⟨a,d,c,ha,had,hd,hc,hc',rfl,rfl,rfl⟩
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hc
      (ha.trans (le_max_left _ _))
  · intro h
    have hu := hy.trans hyu
    have hv0 := hu.trans huv
    by_cases hvz : v = 0
    · have huy : u = 0 := le_antisymm (hvz ▸ huv) hu
      have hyz : y = 0 := le_antisymm (huy ▸ hyu) hy
      exact ⟨0,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
        by simp [hyz],by simp [huy],by simp [hvz]⟩
    · have hvp : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hvz)
      by_cases hcase : u ≤ v^2
      · let a := y/v
        let d := u/v
        have ha : 0 ≤ a := div_nonneg hy hv0
        have had : a ≤ d := div_le_div_of_nonneg_right hyu hv0
        have hdv : d ≤ v := by
          apply (div_le_iff₀ hvp).mpr
          nlinarith
        have ha' : a ≤ u := (div_le_iff₀ hvp).mpr h
        refine ⟨a,d,v,ha,had,hdv.trans hv,hv0,hv,?_,?_,?_⟩
        · exact (div_mul_cancel₀ y hvz).symm
        · rw [show d*v = u by exact div_mul_cancel₀ u hvz,max_eq_right ha']
        · exact (max_eq_right hdv).symm
      · have hup : 0 < u := by nlinarith
        let c := y/u
        have hc : 0 ≤ c := div_nonneg hy hu
        have hcv : c ≤ v := (div_le_iff₀ hup).mpr (by nlinarith)
        have hdc : v*c ≤ u := by
          have h1 := mul_le_mul_of_nonneg_left hcv hv0
          nlinarith
        refine ⟨u,v,c,hu,huv,hv,hc,hcv.trans hv,?_,?_,?_⟩
        · rw [mul_comm]; exact (div_mul_cancel₀ y hup.ne').symm
        · exact (max_eq_left hdc).symm
        · exact (max_eq_left hcv).symm

/-- The exact powered envelope for two observed orders. This form
    avoids real exponents and remains meaningful at zero. -/
theorem product_profile_envelope (m s t : ℕ) (w : ℕ → ℝ)
    (hst : s ≤ t) (htm : t ≤ m) (hw : SortedProductProfile m w) :
    w s ^ (m-t) ≤ w t ^ (m-s) := by
  classical
  obtain ⟨q,hq,hs,hprod⟩ := hw
  have hmon (i j : ℕ) (hij : i ≤ j) (hj : j < m) : q i ≤ q j := by
    induction j with
    | zero =>
      have h : i = 0 := by omega
      simp [h]
    | succ j ih =>
      by_cases h : i = j+1
      · simp [h]
      · exact (ih (by omega) (by omega)).trans (hs j hj)
  let A := ∏ i ∈ Finset.Ico s t, q i
  let B := ∏ i ∈ Finset.Ico t m, q i
  have hn (j : ℕ) (hj : j < m) := (hq j hj).1
  have hB : 0 ≤ B := Finset.prod_nonneg fun i hi => hn i (Finset.mem_Ico.mp hi).2
  have hA : A ^ (m-t) ≤ B ^ (t-s) := by
    have hpoint (i : ℕ) (hi : i ∈ Finset.Ico s t) : q i ^ (m-t) ≤ B := by
      rw [← Nat.card_Ico t m]
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod₀
      · intro j hj
        exact hn i (by have := (Finset.mem_Ico.mp hi).2; omega)
      · intro j hj
        exact hmon i j (by have := Finset.mem_Ico.mp hi; have := Finset.mem_Ico.mp hj; omega)
          (Finset.mem_Ico.mp hj).2
    rw [show A ^ (m-t) = ∏ i ∈ Finset.Ico s t, q i ^ (m-t) by
      simp [A,Finset.prod_pow]]
    rw [← Nat.card_Ico s t,← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro i hi
      exact pow_nonneg (hn i (by have := (Finset.mem_Ico.mp hi).2; omega)) _
    · intro i hi
      exact hpoint i hi
  have hsplit : w s = A * B := by
    rw [hprod s (by omega), Finset.prod_Ico_consecutive q hst htm]
  have ht : w t = B := hprod t htm
  rw [hsplit,ht,mul_pow,show m-s = (t-s)+(m-t) by omega,pow_add]
  exact mul_le_mul_of_nonneg_right hA (pow_nonneg hB _)

/-- Every pair below the powered envelope has an explicit sorted
    product realization, including the zero endpoints. -/
theorem product_profile_pair_realization (m s t : ℕ) (y x : ℝ)
    (hst : s < t) (htm : t < m) (hy : 0 ≤ y) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (h : y ^ (m-t) ≤ x ^ (m-s)) :
    ∃ w : ℕ → ℝ, SortedProductProfile m w ∧ w s = y ∧ w t = x := by
  classical
  have hd : m-t ≠ 0 := by omega
  have he : t-s ≠ 0 := by omega
  have hn : m-s ≠ 0 := by omega
  by_cases hz : x = 0
  · have h' : y ^ (m-t) ≤ (0 : ℝ) ^ (m-t) := by simpa [hz,hd,hn] using h
    have hyz : y = 0 := le_antisymm ((pow_le_pow_iff_left₀ hy (by norm_num) hd).mp h') hy
    let q : ℕ → ℝ := fun _ => 0
    let w : ℕ → ℝ := fun i => ∏ j ∈ Finset.Ico i m, q j
    refine ⟨w,⟨q,by simp [q],by simp [q],fun _ _ => rfl⟩,?_,?_⟩
    · simp [w,q,hyz,hn]
    · simp [w,q,hz,hd]
  · let a := x ^ ((m-t : ℕ) : ℝ)⁻¹
    have ha0 : 0 ≤ a := Real.rpow_nonneg hx _
    have ha1 : a ≤ 1 := Real.rpow_le_one hx hx1 (inv_nonneg.mpr (by positivity))
    have ha : a ^ (m-t) = x := Real.rpow_inv_natCast_pow hx hd
    have hpow : (a ^ (m-s)) ^ (m-t) = x ^ (m-s) := by
      rw [← pow_mul,Nat.mul_comm, pow_mul,ha]
    have hya : y ≤ a ^ (m-s) :=
      (pow_le_pow_iff_left₀ hy (pow_nonneg ha0 _) hd).mp (h.trans_eq hpow.symm)
    have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
    have hya' : y/x ≤ a ^ (t-s) := by
      apply (div_le_iff₀ hxpos).mpr
      rw [← ha,← pow_add,show t-s+(m-t) = m-s by omega]
      exact hya
    let b := (y/x) ^ ((t-s : ℕ) : ℝ)⁻¹
    have hb0 : 0 ≤ b := Real.rpow_nonneg (div_nonneg hy hx) _
    have hb : b ^ (t-s) = y/x := Real.rpow_inv_natCast_pow (div_nonneg hy hx) he
    have hba : b ≤ a := (pow_le_pow_iff_left₀ hb0 ha0 he).mp (hb ▸ hya')
    let q : ℕ → ℝ := fun i => if i < t then b else a
    let w : ℕ → ℝ := fun i => ∏ j ∈ Finset.Ico i m, q j
    have hw1 : SortedProductProfile m w := by
      refine ⟨q,?_,?_,fun _ _ => rfl⟩
      · intro i _
        by_cases hi : i < t <;> simp [q,hi,hb0,hba.trans ha1,ha0,ha1]
      · intro i _
        by_cases hi : i < t
        · by_cases hi' : i+1 < t <;> simp [q,hi,hi',hba]
        · have hi' : ¬ i+1 < t := by omega
          simp [q,hi,hi']
    have ht : w t = x := by
      change ∏ j ∈ Finset.Ico t m, q j = x
      rw [show (∏ j ∈ Finset.Ico t m, q j) = ∏ j ∈ Finset.Ico t m, a by
        apply Finset.prod_congr rfl
        intro j hj
        simp [q, not_lt.mpr (Finset.mem_Ico.mp hj).1]]
      simpa using ha
    have hs : w s = y := by
      change ∏ j ∈ Finset.Ico s m, q j = y
      rw [← Finset.prod_Ico_consecutive q hst.le htm.le]
      change (∏ j ∈ Finset.Ico s t, q j) * w t = y
      rw [ht,show (∏ j ∈ Finset.Ico s t, q j) = ∏ j ∈ Finset.Ico s t, b by
        apply Finset.prod_congr rfl
        intro j hj
        simp [q,(Finset.mem_Ico.mp hj).2]]
      rw [Finset.prod_const,Nat.card_Ico,hb,div_mul_cancel₀ _ hz]
    exact ⟨w,hw1,hs,ht⟩

/-- Sharp two-order numerical region, without a positivity restriction. -/
theorem product_profile_pair_iff (m s t : ℕ) (y x : ℝ)
    (hst : s < t) (htm : t < m) (hy : 0 ≤ y) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (∃ w : ℕ → ℝ, SortedProductProfile m w ∧ w s = y ∧ w t = x) ↔
      y ^ (m-t) ≤ x ^ (m-s) := by
  constructor
  · rintro ⟨w,hw,hy',hx'⟩
    simpa [hy',hx'] using product_profile_envelope m s t w hst.le htm.le hw
  · exact product_profile_pair_realization m s t y x hst htm hy hx hx1

/-- The independent three-factor boundary as a special case of the
    general log-concavity classification. -/
theorem product_three_profile_iff (y u v : ℝ)
    (hy : 0 ≤ y) (hyu : y ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (∃ a b c : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1 ∧
      y = a*b*c ∧ u = b*c ∧ v = c) ↔
        y*v ≤ u^2 ∧ u ≤ v^2 := by
  constructor
  · rintro ⟨a,b,c,ha,hab,hbc,hc,rfl,rfl,rfl⟩
    have hb := ha.trans hab
    have hc0 := hb.trans hbc
    constructor
    · have h1 := mul_le_mul_of_nonneg_right hab (mul_nonneg hb (mul_nonneg hc0 hc0))
      nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right hbc hc0]
  · rintro ⟨h1,h2⟩
    have hu := hy.trans hyu
    have hv0 := hu.trans huv
    by_cases hz : u = 0
    · have hyz := le_antisymm (hz ▸ hyu) hy
      exact ⟨0,0,v,by norm_num,by norm_num,hv0,hv,
        by simp [hyz],by simp [hz],rfl⟩
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
      have hvp := hup.trans_le huv
      let a := y/u
      let b := u/v
      have ha : 0 ≤ a := div_nonneg hy hu
      have hab : a ≤ b := by
        apply (div_le_div_iff₀ hup hvp).mpr
        nlinarith
      have hbv : b ≤ v := by
        apply (div_le_iff₀ hvp).mpr
        nlinarith
      have hbc : b*v = u := div_mul_cancel₀ _ hvp.ne'
      refine ⟨a,b,v,ha,hab,hbv,hv,?_,hbc.symm,rfl⟩
      rw [mul_assoc,hbc]
      exact (div_mul_cancel₀ y hz).symm

/-- For sorted factors in the unit interval, removing at most s
    coordinates is optimized by removing the first s. The proof compares
    the two symmetric differences and works even for zero factors. -/
theorem sorted_suffix_max (m s : ℕ) (q : ℕ → ℝ) (hsm : s ≤ m)
    (hq : ∀ i < m, 0 ≤ q i ∧ q i ≤ 1)
    (hs : ∀ i j, i ≤ j → j < m → q i ≤ q j)
    (T : Finset ℕ) (hT : T ⊆ Finset.range m) (hcard : m-s ≤ T.card) :
    (∏ i ∈ T, q i) ≤ ∏ i ∈ Finset.Ico s m, q i := by
  classical
  have ht (i : ℕ) (hi : i ∈ T) := Finset.mem_range.mp (hT hi)
  by_cases he : s=m
  · rw [he]
    simp only [Finset.Ico_self,Finset.prod_empty]
    exact Finset.prod_le_one₀ (fun i hi => (hq i (ht i hi)).1) (fun i hi => (hq i (ht i hi)).2)
  · have hslt : s<m := by omega
    let S := Finset.Ico s m
    have hS : S.card ≤ T.card := by simpa [S] using hcard
    have hD : (S \ T).card ≤ (T \ S).card :=
      Finset.card_sdiff_le_card_sdiff_iff.mpr hS
    have hpivot := hq s hslt
    have hleft : (∏ i ∈ T \ S, q i) ≤ q s ^ (T \ S).card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod₀
      · intro i hi
        exact (hq i (ht i (Finset.mem_sdiff.mp hi).1)).1
      · intro i hi
        have hmem := Finset.mem_sdiff.mp hi
        have hi' := ht i hmem.1
        have hlt : i < s := by
          by_contra! h
          exact hmem.2 (Finset.mem_Ico.mpr ⟨h,hi'⟩)
        exact hs i s hlt.le hslt
    have hright : q s ^ (S \ T).card ≤ ∏ i ∈ S \ T, q i := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod₀
      · exact fun _ _ => hpivot.1
      · intro i hi
        have hmem := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hi).1
        exact hs s i hmem.1 hmem.2
    have hdiff := hleft.trans ((pow_le_pow_of_le_one hpivot.1 hpivot.2 hD).trans hright)
    have hcommon : 0 ≤ ∏ i ∈ T ∩ S, q i :=
      Finset.prod_nonneg fun i hi => (hq i (ht i (Finset.mem_inter.mp hi).1)).1
    have hsplitT : (∏ i ∈ T \ S, q i) * ∏ i ∈ T ∩ S, q i = ∏ i ∈ T, q i := by
      have hsd : T \ (T ∩ S) = T \ S := by ext i; simp
      rw [← hsd]
      exact Finset.prod_sdiff Finset.inter_subset_left
    have hsplitS : (∏ i ∈ S \ T, q i) * ∏ i ∈ T ∩ S, q i = ∏ i ∈ S, q i := by
      have hsd : S \ (T ∩ S) = S \ T := by ext i; simp
      rw [← hsd]
      exact Finset.prod_sdiff Finset.inter_subset_right
    change (∏ i ∈ T, q i) ≤ ∏ i ∈ S, q i
    rw [← hsplitT,← hsplitS]
    exact mul_le_mul_of_nonneg_right hdiff hcommon

end Nightfall.Recoverability
