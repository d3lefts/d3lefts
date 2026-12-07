import GSPRevisedCodingStatements
import GSPPrefixKraft

namespace Nightfall.GSP.RevisedCoding
open Nightfall.GEv6 Nightfall.GSP.Information
open InformationTheory
open scoped BigOperators
open Filter
noncomputable section

theorem kraft_sufficiency : Frozen_kraft_sufficiency := by
  intro V _ l h
  obtain ⟨w, hi, hp, hl⟩ := Nightfall.GSP.Coding.Vendor.exists_finite_binary_code l h
  exact ⟨w, ⟨hi, hp⟩, hl⟩

theorem sum_on_support {V : Type} [Fintype V] (p f : V → ℝ)
    (hz : ∀ v, ¬0 < p v → f v = 0) :
    (∑ x : PositiveSupport p, f x.1) = ∑ x, f x := by
  classical
  let s : Finset V := Finset.univ.filter (fun v => 0 < p v)
  have hs : ∀ x : V, x ∈ s ↔ 0 < p x := by simp [s]
  letI : Fintype {v : V // 0 < p v} := supportFintype p
  change (∑ x : {v : V // 0 < p v}, f x.1) = ∑ x, f x
  rw [← Finset.sum_subtype s hs f]
  exact Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => hz i (by simpa [s] using hi))

theorem support_total {V : Type} [Fintype V] (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) (h1 : ∑ v, p v = 1) :
    ∑ v : PositiveSupport p, onSupport p v = 1 := by
  change (∑ v : PositiveSupport p, p v.1) = 1
  rw [sum_on_support p p (fun v hv => le_antisymm (le_of_not_gt hv) (hp v)), h1]

theorem support_entropy {V : Type} [Fintype V] (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) : entropyBits (onSupport p) = entropyBits p := by
  unfold entropyBits Nightfall.GEv6.entropy onSupport
  rw [sum_on_support p (fun v => Real.negMulLog (p v))]
  intro v hv
  rw [le_antisymm (le_of_not_gt hv) (hp v)]
  simp

theorem prefix_kraft {V : Type} [Fintype V] (w : V → List (Fin 2))
    (hw : PrefixCode w) : (∑ v, (1 / 2 : ℝ) ^ (w v).length) ≤ 1 := by
  classical
  let S : Finset (List (Fin 2)) := Finset.univ.image w
  have hS : (S : Set (List (Fin 2))) = Set.range w := by ext a; simp [S]
  have h := InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one
    (show InformationTheory.IsPrefixFree (S : Set (List (Fin 2))) from hS ▸ hw.2)
  have hsum : (∑ a ∈ S, (1 / 2 : ℝ) ^ a.length) =
      ∑ v, (1 / 2 : ℝ) ^ (w v).length := by
    unfold S
    rw [Finset.sum_image]
    exact fun a _ b _ hab => hw.1 hab
  rw [← hsum]
  simpa using h

theorem lower_positive {V : Type} [Fintype V] (p : V → ℝ)
    (hp : ∀ v, 0 < p v) (h1 : ∑ v, p v = 1)
    (w : V → List (Fin 2)) (hw : PrefixCode w) :
    entropyBits p ≤ expectedLength p w := by
  let k : V → ℝ := fun v => (1 / 2 : ℝ) ^ (w v).length
  have hk : ∀ v, 0 < k v := fun v => by dsimp [k]; positivity
  have hK : ∑ v, k v ≤ 1 := prefix_kraft w hw
  have ht (v : V) : p v * Real.log (k v / p v) ≤ k v - p v := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hk v) (hp v))
    have hh := mul_le_mul_of_nonneg_left h (hp v).le
    have he : p v * (k v / p v - 1) = k v - p v := by
      field_simp [(hp v).ne'] <;> ring
    rwa [he] at hh
  have hsum : (∑ v, p v * Real.log (k v / p v)) ≤ 0 := by
    calc
      _ ≤ ∑ v, (k v - p v) := Finset.sum_le_sum (fun v _ => ht v)
      _ = (∑ v, k v) - 1 := by rw [Finset.sum_sub_distrib, h1]
      _ ≤ 0 := sub_nonpos.mpr hK
  have hterm (v : V) : p v * Real.log (k v / p v) =
      Real.negMulLog (p v) - Real.log 2 * (p v * (w v).length) := by
    rw [Real.log_div (hk v).ne' (hp v).ne']
    unfold k Real.negMulLog
    rw [Real.log_pow, Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
      (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  unfold entropyBits Nightfall.GEv6.entropy expectedLength
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  linarith

theorem upper_positive {V : Type} [Fintype V] (p : V → ℝ)
    (hp : ∀ v, 0 < p v) (h1 : ∑ v, p v = 1) :
    ∃ w : V → List (Fin 2), PrefixCode w ∧ expectedLength p w < entropyBits p + 1 := by
  classical
  have hp1 (v : V) : p v ≤ 1 :=
    (Finset.single_le_sum (fun i _ => (hp i).le) (Finset.mem_univ v)).trans_eq h1
  have hn : Nonempty V := by
    by_contra! he
    letI : IsEmpty V := he
    simp at h1
  let L : V → ℕ := fun v => ⌈-Real.logb 2 (p v)⌉₊
  have hL (v : V) : (1 / 2 : ℝ) ^ L v ≤ p v := by
    apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (1 / 2 : ℝ) ^ L v) (hp v)).mp
    rw [Real.logb_pow, Real.logb_div (by norm_num : (1 : ℝ) ≠ 0)
      (by norm_num : (2 : ℝ) ≠ 0), Real.logb_one,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    have hh : -Real.logb 2 (p v) ≤ (L v : ℝ) := Nat.le_ceil _
    linarith
  have hK : (∑ v, (1 / 2 : ℝ) ^ L v) ≤ 1 :=
    (Finset.sum_le_sum (fun v _ => hL v)).trans_eq h1
  obtain ⟨w, hw, hl⟩ := kraft_sufficiency V L hK
  refine ⟨w, hw, ?_⟩
  have hlt (v : V) : p v * (w v).length <
      p v * (-Real.logb 2 (p v) + 1) := by
    rw [hl]
    have hnonneg : 0 ≤ -Real.logb 2 (p v) :=
      neg_nonneg.mpr (Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (hp v).le (hp1 v))
    exact mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one hnonneg) (hp v)
  unfold expectedLength
  calc
    _ < ∑ v, p v * (-Real.logb 2 (p v) + 1) := by
      letI := hn
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hlt v)
    _ = entropyBits p + 1 := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, h1]
      congr 1
      unfold entropyBits Nightfall.GEv6.entropy
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v _
      unfold Real.logb Real.negMulLog
      ring

theorem prefix_source_bound : Frozen_prefix_source_bound := by
  intro V _ p hp h1
  have hpos (v : PositiveSupport p) : 0 < onSupport p v := v.2
  have htotal := support_total p hp h1
  have he := support_entropy p hp
  constructor
  · intro w hw
    rw [← he]
    exact lower_positive _ hpos htotal w hw
  · rw [← he]
    exact upper_positive _ hpos htotal

/-- Finite attainment: an existing code gives an upper cutoff, and positive
probability on the support bounds each length individually below that cutoff.
Hence all potentially improving length vectors lie in a finite function space. -/
theorem prefix_minimum : Frozen_prefix_minimum := by
  intro V _ p hp h1
  classical
  obtain ⟨hlo, w₀, hw₀, hhi⟩ := prefix_source_bound V p hp h1
  let B := expectedLength (onSupport p) w₀
  have hB : 0 ≤ B := by
    unfold B expectedLength
    exact Finset.sum_nonneg (fun v _ => mul_nonneg (hp v.1) (by positivity))
  let L : PositiveSupport p → ℕ := fun v => ⌈B / onSupport p v⌉₊
  let T : Finset ((v : PositiveSupport p) → Fin (L v + 1)) := Finset.univ
  let cost : ((v : PositiveSupport p) → Fin (L v + 1)) → ℝ :=
    fun l => ∑ v, onSupport p v * (l v).val
  let S : Finset ℝ := (T.image cost).filter (fun r => r ∈ costSet p)
  have hin (w : PositiveSupport p → List (Fin 2)) (hw : PrefixCode w)
      (hle : expectedLength (onSupport p) w ≤ B) :
      expectedLength (onSupport p) w ∈ S := by
    have hlen (v : PositiveSupport p) : (w v).length ≤ L v := by
      have hv : 0 < onSupport p v := v.2
      have ht : onSupport p v * ((w v).length : ℝ) ≤ B :=
        (Finset.single_le_sum (fun i _ => mul_nonneg (hp i.1) (by positivity))
          (Finset.mem_univ v)).trans hle
      have hdiv : ((w v).length : ℝ) ≤ B / onSupport p v :=
        (le_div_iff₀ hv).mpr (by simpa [mul_comm] using ht)
      exact_mod_cast hdiv.trans (Nat.le_ceil _)
    let l : (v : PositiveSupport p) → Fin (L v + 1) :=
      fun v => ⟨(w v).length, Nat.lt_succ_of_le (hlen v)⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
    · exact ⟨w, hw, rfl⟩
  have hBS : B ∈ S := hin w₀ hw₀ le_rfl
  let r := S.min' ⟨B, hBS⟩
  have hrS : r ∈ S := Finset.min'_mem _ _
  have hr : r ∈ costSet p := (Finset.mem_filter.mp hrS).2
  have hleast : IsLeast (costSet p) r := by
    refine ⟨hr, ?_⟩
    rintro b ⟨w, hw, rfl⟩
    by_cases hb : expectedLength (onSupport p) w ≤ B
    · exact Finset.min'_le _ _ (hin w hw hb)
    · exact (Finset.min'_le _ _ hBS).trans (le_of_lt (lt_of_not_ge hb))
  have hopt : optimalLength p = r := hleast.csInf_eq
  rw [hopt]
  refine ⟨hleast, ?_, (hleast.2 ⟨w₀, hw₀, rfl⟩).trans_lt hhi⟩
  obtain ⟨w, hw, he⟩ := hr
  exact he ▸ hlo w hw

theorem iid_prefix_rate : Frozen_iid_prefix_rate := by
  intro V _ _ p hp h1
  have hm (m : ℕ) : (∑ x, blockMass p m x) = 1 := by
    unfold blockMass
    rw [prodMass_sum]
    simp [h1]
  have hnonneg (m : ℕ) (x : Fin m → V) : 0 ≤ blockMass p m x := by
    unfold blockMass prodMass
    exact Finset.prod_nonneg (fun i _ => hp (x i))
  have hentropy (m : ℕ) : entropyBits (blockMass p m) = (m : ℝ) * entropyBits p := by
    unfold entropyBits blockMass
    rw [entropy_product _ (fun _ => hp) (fun _ => h1)]
    simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have hb (m : ℕ) : (m : ℝ) * entropyBits p ≤ optimalLength (blockMass p m) ∧
      optimalLength (blockMass p m) < (m : ℝ) * entropyBits p + 1 := by
    simpa only [hentropy m] using (prefix_minimum (Fin m → V) (blockMass p m) (hnonneg m) (hm m)).2
  refine ⟨hb, ?_⟩
  have hl : ∀ᶠ m : ℕ in atTop, entropyBits p ≤ optimalLength (blockMass p m) / (m : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    exact (le_div_iff₀ hm').mpr (by simpa [mul_comm] using (hb m).1)
  have hu : ∀ᶠ m : ℕ in atTop, optimalLength (blockMass p m) / (m : ℝ) ≤
      entropyBits p + 1 / (m : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    apply (div_le_iff₀ hm').mpr
    have h := (hb m).2.le
    rw [add_mul, div_mul_cancel₀ _ hm'.ne']
    simpa [mul_comm] using h
  have h0 : Tendsto (fun _ : ℕ => entropyBits p) atTop (nhds (entropyBits p)) :=
    tendsto_const_nhds
  have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hupper : Tendsto (fun m : ℕ => entropyBits p + 1 / (m : ℝ)) atTop (nhds (entropyBits p)) := by
    simpa only [add_zero] using h0.add hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hupper hl hu

theorem binary_field_width : Frozen_binary_field_width := by
  intro S _ q r b hq hc
  rw [Nightfall.GSP.Digital.binary_register_minimum, hc, ← Real.natCeil_logb_natCast]
  push_cast
  rw [Real.logb_pow]

end
end Nightfall.GSP.RevisedCoding
