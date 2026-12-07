import GSPRevisedCodingEndpoints

namespace Nightfall.GSP.RevisedCoding
open Nightfall.GEv6 Nightfall.GSP.Information
open InformationTheory Filter
open scoped BigOperators
noncomputable section

def PrefixRadix {V : Type} {D : ℕ} (w : V → List (Fin D)) : Prop :=
  Function.Injective w ∧ IsPrefixFree (Set.range w)

def expectedRadix {V : Type} [Fintype V] {D : ℕ} (p : V → ℝ) (w : V → List (Fin D)) : ℝ :=
  ∑ v, p v * (w v).length

def entropyRadix {V : Type} [Fintype V] (D : ℕ) (p : V → ℝ) : ℝ :=
  Nightfall.GEv6.entropy p / Real.log D

def costSetRadix {V : Type} [Fintype V] (D : ℕ) (p : V → ℝ) : Set ℝ :=
  {r | ∃ w : PositiveSupport p → List (Fin D), PrefixRadix w ∧
    expectedRadix (onSupport p) w = r}

def optimalRadix {V : Type} [Fintype V] (D : ℕ) (p : V → ℝ) : ℝ :=
  sInf (costSetRadix D p)

theorem exists_radix_code (D : ℕ) (hD : 1 < D) {I : Type} [Fintype I] (l : I → ℕ)
    (h_sum : (∑ i, (1 / D : ℝ) ^ l i) ≤ 1) :
    ∃ w : I → List (Fin D), Function.Injective w ∧
      IsPrefixFree (Set.range w) ∧ ∀ i, (w i).length = l i := by
  classical
  let e₀ : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let e : Fin (Fintype.card I) ≃ I := (Tuple.sort (l ∘ e₀)).trans e₀
  have hm : Monotone (l ∘ e) := by
    simpa [e, Function.comp_assoc] using Tuple.monotone_sort (l ∘ e₀)
  have hs : (∑ i : Fin (Fintype.card I), (1 / D : ℝ) ^ (l ∘ e) i) ≤ 1 :=
    (Equiv.sum_comp e (fun i => (1 / D : ℝ) ^ l i)).trans_le h_sum
  obtain ⟨w, hi, hp, hl⟩ := Nightfall.GSP.Coding.Vendor.exists_code_fin (D := D) hD hm hs
  refine ⟨w ∘ e.symm, hi.comp e.symm.injective, ?_, ?_⟩
  · have hr : Set.range (w ∘ e.symm) = Set.range w := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e i, by simp⟩
    rw [hr]
    exact hp
  · intro i
    simpa [Function.comp_def] using hl (e.symm i)

theorem radix_support_entropy (D : ℕ) {V : Type} [Fintype V] (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) : entropyRadix D (onSupport p) = entropyRadix D p := by
  unfold entropyRadix Nightfall.GEv6.entropy onSupport
  rw [sum_on_support p (fun v => Real.negMulLog (p v))]
  intro v hv
  rw [le_antisymm (le_of_not_gt hv) (hp v)]
  simp

theorem radix_kraft_min (D : ℕ) (hD : 1 < D) {V : Type} [Fintype V] (w : V → List (Fin D))
    (hw : PrefixRadix w) : (∑ v, (1 / D : ℝ) ^ (w v).length) ≤ 1 := by
  classical
  letI : NeZero D := ⟨by omega⟩
  let S : Finset (List (Fin D)) := Finset.univ.image w
  have hS : (S : Set (List (Fin D))) = Set.range w := by ext a; simp [S]
  have h := InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one
    (show InformationTheory.IsPrefixFree (S : Set (List (Fin D))) from hS ▸ hw.2)
  have hsum : (∑ a ∈ S, (1 / D : ℝ) ^ a.length) =
      ∑ v, (1 / D : ℝ) ^ (w v).length := by
    unfold S
    rw [Finset.sum_image]
    exact fun a _ b _ hab => hw.1 hab
  rw [← hsum]
  simpa using h

theorem radix_lower_positive (D : ℕ) (hD : 1 < D) {V : Type} [Fintype V] (p : V → ℝ)
    (hp : ∀ v, 0 < p v) (h1 : ∑ v, p v = 1)
    (w : V → List (Fin D)) (hw : PrefixRadix w) :
    entropyRadix D p ≤ expectedRadix p w := by
  let k : V → ℝ := fun v => (1 / D : ℝ) ^ (w v).length
  have hk : ∀ v, 0 < k v := fun v => by
    have hd : (1 : ℝ) < D := by exact_mod_cast hD
    dsimp [k]; positivity
  have hK : ∑ v, k v ≤ 1 := radix_kraft_min D hD w hw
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
      Real.negMulLog (p v) - Real.log D * (p v * (w v).length) := by
    rw [Real.log_div (hk v).ne' (hp v).ne']
    unfold k Real.negMulLog
    rw [Real.log_pow, Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
      (ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1) (by exact_mod_cast hD : (1 : ℝ) < D))), Real.log_one]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  unfold entropyRadix Nightfall.GEv6.entropy expectedRadix
  apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast hD : (1 : ℝ) < D))).mpr
  linarith

theorem radix_upper_positive (D : ℕ) (hD : 1 < D) {V : Type} [Fintype V] (p : V → ℝ)
    (hp : ∀ v, 0 < p v) (h1 : ∑ v, p v = 1) :
    ∃ w : V → List (Fin D), PrefixRadix w ∧ expectedRadix p w < entropyRadix D p + 1 := by
  classical
  have hd : (1 : ℝ) < D := by exact_mod_cast hD
  have hp1 (v : V) : p v ≤ 1 :=
    (Finset.single_le_sum (fun i _ => (hp i).le) (Finset.mem_univ v)).trans_eq h1
  have hn : Nonempty V := by
    by_contra! he
    letI : IsEmpty V := he
    simp at h1
  let L : V → ℕ := fun v => ⌈-Real.logb D (p v)⌉₊
  have hL (v : V) : (1 / D : ℝ) ^ L v ≤ p v := by
    apply (Real.logb_le_logb (by exact_mod_cast hD : (1 : ℝ) < D)
      (by positivity : 0 < (1 / D : ℝ) ^ L v) (hp v)).mp
    rw [Real.logb_pow, Real.logb_div (by norm_num : (1 : ℝ) ≠ 0)
      (ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1) (by exact_mod_cast hD : (1 : ℝ) < D))), Real.logb_one,
      Real.logb_self_eq_one (by exact_mod_cast hD : (1 : ℝ) < D)]
    have hh : -Real.logb D (p v) ≤ (L v : ℝ) := Nat.le_ceil _
    linarith
  have hK : (∑ v, (1 / D : ℝ) ^ L v) ≤ 1 :=
    (Finset.sum_le_sum (fun v _ => hL v)).trans_eq h1
  obtain ⟨w, hi, hw, hl⟩ := exists_radix_code D hD L hK
  refine ⟨w, ⟨hi,hw⟩, ?_⟩
  have hlt (v : V) : p v * (w v).length <
      p v * (-Real.logb D (p v) + 1) := by
    rw [hl]
    have hnonneg : 0 ≤ -Real.logb D (p v) :=
      neg_nonneg.mpr (Real.logb_nonpos (by exact_mod_cast hD : (1 : ℝ) < D) (hp v).le (hp1 v))
    exact mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one hnonneg) (hp v)
  unfold expectedRadix
  calc
    _ < ∑ v, p v * (-Real.logb D (p v) + 1) := by
      letI := hn
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hlt v)
    _ = entropyRadix D p + 1 := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, h1]
      congr 1
      unfold entropyRadix Nightfall.GEv6.entropy
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v _
      unfold Real.logb Real.negMulLog
      ring

theorem radix_source_bound (D : ℕ) (hD : 1 < D) (V : Type) [Fintype V]
    (p : V → ℝ) (hp : ∀ v,0 ≤ p v) (h1 : ∑ v,p v = 1) :
    (∀ w : PositiveSupport p → List (Fin D), PrefixRadix w →
      entropyRadix D p ≤ expectedRadix (onSupport p) w) ∧
    (∃ w : PositiveSupport p → List (Fin D), PrefixRadix w ∧
      expectedRadix (onSupport p) w < entropyRadix D p+1) := by
  have hpos (v : PositiveSupport p) : 0 < onSupport p v := v.2
  have htotal := support_total p hp h1
  have he := radix_support_entropy D p hp
  constructor
  · intro w hw
    rw [← he]
    exact radix_lower_positive D hD _ hpos htotal w hw
  · rw [← he]
    exact radix_upper_positive D hD _ hpos htotal

/-- Finite attainment: an existing code gives an upper cutoff, and positive
probability on the support bounds each length individually below that cutoff.
Hence all potentially improving length vectors lie in a finite function space. -/
theorem radix_prefix_minimum (D : ℕ) (hD : 1 < D) (V : Type) [Fintype V]
    (p : V → ℝ) (hp : ∀ v,0 ≤ p v) (h1 : ∑ v,p v = 1) :
    IsLeast (costSetRadix D p) (optimalRadix D p) ∧ entropyRadix D p ≤ optimalRadix D p ∧
      optimalRadix D p < entropyRadix D p+1 := by
  classical
  obtain ⟨hlo, w₀, hw₀, hhi⟩ := radix_source_bound D hD V p hp h1
  let B := expectedRadix (onSupport p) w₀
  have hB : 0 ≤ B := by
    unfold B expectedRadix
    exact Finset.sum_nonneg (fun v _ => mul_nonneg (hp v.1) (by positivity))
  let L : PositiveSupport p → ℕ := fun v => ⌈B / onSupport p v⌉₊
  let T : Finset ((v : PositiveSupport p) → Fin (L v + 1)) := Finset.univ
  let cost : ((v : PositiveSupport p) → Fin (L v + 1)) → ℝ :=
    fun l => ∑ v, onSupport p v * (l v).val
  let S : Finset ℝ := (T.image cost).filter (fun r => r ∈ costSetRadix D p)
  have hin (w : PositiveSupport p → List (Fin D)) (hw : PrefixRadix w)
      (hle : expectedRadix (onSupport p) w ≤ B) :
      expectedRadix (onSupport p) w ∈ S := by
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
  have hr : r ∈ costSetRadix D p := (Finset.mem_filter.mp hrS).2
  have hleast : IsLeast (costSetRadix D p) r := by
    refine ⟨hr, ?_⟩
    rintro b ⟨w, hw, rfl⟩
    by_cases hb : expectedRadix (onSupport p) w ≤ B
    · exact Finset.min'_le _ _ (hin w hw hb)
    · exact (Finset.min'_le _ _ hBS).trans (le_of_lt (lt_of_not_ge hb))
  have hopt : optimalRadix D p = r := hleast.csInf_eq
  rw [hopt]
  refine ⟨hleast, ?_, (hleast.2 ⟨w₀, hw₀, rfl⟩).trans_lt hhi⟩
  obtain ⟨w, hw, he⟩ := hr
  exact he ▸ hlo w hw

theorem radix_iid_prefix_rate (D : ℕ) (hD : 1 < D) (V : Type)
    [Fintype V] [DecidableEq V] (p : V → ℝ) (hp : ∀ v,0 ≤ p v) (h1 : ∑ v,p v = 1) :
    (∀ m : ℕ, (m : ℝ) * entropyRadix D p ≤ optimalRadix D (blockMass p m) ∧
      optimalRadix D (blockMass p m) < (m : ℝ) * entropyRadix D p + 1) ∧
      Filter.Tendsto (fun m : ℕ => optimalRadix D (blockMass p m)/(m:ℝ))
        Filter.atTop (nhds (entropyRadix D p)) := by
  have hm (m : ℕ) : (∑ x, blockMass p m x) = 1 := by
    unfold blockMass
    rw [prodMass_sum]
    simp [h1]
  have hnonneg (m : ℕ) (x : Fin m → V) : 0 ≤ blockMass p m x := by
    unfold blockMass prodMass
    exact Finset.prod_nonneg (fun i _ => hp (x i))
  have hentropy (m : ℕ) : entropyRadix D (blockMass p m) = (m : ℝ) * entropyRadix D p := by
    unfold entropyRadix blockMass
    rw [entropy_product _ (fun _ => hp) (fun _ => h1)]
    simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have hb (m : ℕ) : (m : ℝ) * entropyRadix D p ≤ optimalRadix D (blockMass p m) ∧
      optimalRadix D (blockMass p m) < (m : ℝ) * entropyRadix D p + 1 := by
    simpa only [hentropy m] using (radix_prefix_minimum D hD (Fin m → V) (blockMass p m) (hnonneg m) (hm m)).2
  refine ⟨hb, ?_⟩
  have hl : ∀ᶠ m : ℕ in atTop, entropyRadix D p ≤ optimalRadix D (blockMass p m) / (m : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    exact (le_div_iff₀ hm').mpr (by simpa [mul_comm] using (hb m).1)
  have hu : ∀ᶠ m : ℕ in atTop, optimalRadix D (blockMass p m) / (m : ℝ) ≤
      entropyRadix D p + 1 / (m : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    apply (div_le_iff₀ hm').mpr
    have h := (hb m).2.le
    rw [add_mul, div_mul_cancel₀ _ hm'.ne']
    simpa [mul_comm] using h
  have h0 : Tendsto (fun _ : ℕ => entropyRadix D p) atTop (nhds (entropyRadix D p)) :=
    tendsto_const_nhds
  have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hupper : Tendsto (fun m : ℕ => entropyRadix D p + 1 / (m : ℝ)) atTop (nhds (entropyRadix D p)) := by
    simpa only [add_zero] using h0.add hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hupper hl hu

end
end Nightfall.GSP.RevisedCoding
