import Mathlib

/- Finite Kraft converse. Adapted from Elazar Gershuni, Apache-2.0,
https://github.com/elazarg/kraft/tree/7533809d9fa74da64d413ee58d0cb881e1573f18
Only the finite construction is retained; imported modules are flattened and namespaced.
Original copyright notices retained below. -/

/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/



/-!
# List Helpers

This file provides a utility lemma for list prefixes and injective mappings.

## Main results

* `List.IsPrefix.gsp_kraft_map_iff`: Mapping an injective function over lists preserves prefix
  relationships.
-/


open List

/-- Mapping an injective function over lists preserves prefix relationships in both directions. -/
lemma List.IsPrefix.gsp_kraft_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l₁ l₂ : List α} :
    l₁.map f <+: l₂.map f ↔ l₁ <+: l₂ := by
  constructor
  · intro h
    rcases h with ⟨t, ht⟩

    have htake' : (l₂.take l₁.length).map f = l₁.map f := by
      have := congrArg (fun s => s.take l₁.length) ht.symm
      simpa [take_append, length_map] using this

    refine ⟨l₂.drop l₁.length, ?_⟩
    -- `take_append_drop` says: take n l₂ ++ drop n l₂ = l₂
    simpa [Function.Injective.list_map hf htake'] using (take_append_drop l₁.length l₂)

  · intro h
    exact List.IsPrefix.map f h


/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/







namespace Nightfall.GSP.Coding.Vendor
open InformationTheory

open Nat

/-!
Internal implementation: fixed-width digits built from `Nat.digits`.
Public API at the bottom exposes only:

* `kraftCodeword`
* `kraftCodeword_length`
* `kraftCodeword_prefix_iff_div`
* `kraftCodeword_inj`
-/

section BE

/-- Fixed-width little-endian digits: take low digits, pad with zeros. -/
private def digitsLE_fixed (D n width : ℕ) : List ℕ :=
  let ds := (Nat.digits D n).take width
  ds ++ List.replicate (width - ds.length) 0

/-- Fixed-width big-endian digits. -/
private def digitsBE_fixed (D n width : ℕ) : List ℕ :=
  (digitsLE_fixed D n width).reverse

private lemma digitsLE_fixed_length (D n width : ℕ) :
    (digitsLE_fixed D n width).length = width := by
  unfold digitsLE_fixed
  set ds := (Nat.digits D n).take width with hds
  -- length(ds ++ replicate (width - ds.length) 0) = width
  simp [ds, List.length_append, List.length_replicate]

private lemma digitsBE_fixed_length (D n width : ℕ) :
    (digitsBE_fixed D n width).length = width := by
  simp [digitsBE_fixed, digitsLE_fixed_length]

private lemma digitsLE_fixed_lt_base {D n width d : ℕ} (hD : 1 < D) :
    d ∈ digitsLE_fixed D n width → d < D := by
  intro hd
  unfold digitsLE_fixed at hd
  set ds := (Nat.digits D n).take width with hds
  -- membership in append
  rcases List.mem_append.mp hd with hd' | hd'
  · -- comes from `take`, hence from `digits`
    exact Nat.digits_lt_base hD (List.mem_of_mem_take (by simpa [hds] using hd'))
  · -- comes from replicate zeros
    have : d = 0 := List.eq_of_mem_replicate (by simpa using hd')
    subst this
    exact lt_trans Nat.zero_lt_one hD

private lemma digitsBE_fixed_lt_base {D n width d : ℕ} (hD : 1 < D) :
    d ∈ digitsBE_fixed D n width → d < D := by
  intro hd
  have : d ∈ digitsLE_fixed D n width := by
    -- mem(reverse xs) ↔ mem xs
    simpa [digitsBE_fixed] using List.mem_reverse.mp hd
  exact digitsLE_fixed_lt_base hD this

/-- Under `n < D^width`, `ofDigits` of the fixed-width LE digits is `n`. -/
private lemma ofDigits_digitsLE_fixed
  {D n width : ℕ} (hD : 1 < D) (hn : n < D^width) :
  Nat.ofDigits D (digitsLE_fixed D n width) = n := by
  -- `digits_length_le_iff` gives `(digits D n).length ≤ width`
  have hlen : (Nat.digits D n).length ≤ width :=
    (Nat.digits_length_le_iff hD n).2 hn
  -- thus `take width` is no-op
  have ht : (Nat.digits D n).take width = Nat.digits D n :=
    List.take_of_length_le hlen
  unfold digitsLE_fixed
  -- `ofDigits` ignores trailing zeros
  simp [ht, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]

private lemma div_pow_lt_pow_of_lt {D m v w : ℕ} (hDpos : 0 < D) (hm : m < D^v) (hwv : w ≤ v) :
    m / D^(v-w) < D^w := by
  have hvpow : D^v = D^(v-w) * D^w := by
    calc D^v = D^((v-w)+w) := by simp [Nat.sub_add_cancel hwv]
      _ = D^(v-w) * D^w := by simp [Nat.pow_add]
  have : m < D^(v-w) * D^w := by simpa [hvpow] using hm
  have hpos : 0 < D^(v-w) := Nat.pow_pos hDpos
  exact (Nat.div_lt_iff_lt_mul hpos).2
    (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this)

/-- LE bridge: dropping `(v-w)` low digits corresponds to dividing by `D^(v-w)`. -/
private lemma digitsLE_fixed_drop_eq_div
  {D m w v : ℕ} (hD : 1 < D) (hm : m < D^v) (hvw : w ≤ v) :
  (digitsLE_fixed D m v).drop (v - w) =
    digitsLE_fixed D (m / D^(v-w)) w := by
  have hDpos : 0 < D := lt_trans Nat.zero_lt_one hD

  have wL :
      ∀ d ∈ (digitsLE_fixed D m v).drop (v-w), d < D := by
    intro d hd
    exact digitsLE_fixed_lt_base hD
      (List.mem_of_mem_drop hd)

  have wR :
      ∀ d ∈ digitsLE_fixed D (m / D^(v-w)) w, d < D := by
    intro d hd
    exact digitsLE_fixed_lt_base hD hd

  have h_ofDigits_L :
      Nat.ofDigits D ((digitsLE_fixed D m v).drop (v-w))
        = Nat.ofDigits D (digitsLE_fixed D m v) / D^(v-w) := by
    -- `ofDigits_div_pow_eq_ofDigits_drop` gives `/` = ofDigits(drop); rearrange
    simpa [eq_comm] using
      (Nat.ofDigits_div_pow_eq_ofDigits_drop
        (p := D) (i := v - w) (hpos := hDpos)
        (digits := digitsLE_fixed D m v)
        (w₁ := fun _ => digitsLE_fixed_lt_base hD)).symm

  have hq : m / D^(v-w) < D^w := div_pow_lt_pow_of_lt hDpos hm hvw

  -- conclude list equality by `ofDigits` injectivity (fixed length + digit bounds)
  apply Nat.ofDigits_inj_of_len_eq (b := D) hD
  · -- length equality
    simp [digitsLE_fixed_length, hvw, Nat.sub_sub_right]
  · exact wL
  · exact wR
  · -- ofDigits equality
    calc
      Nat.ofDigits D ((digitsLE_fixed D m v).drop (v-w))
          = Nat.ofDigits D (digitsLE_fixed D m v) / D^(v-w) := h_ofDigits_L
      _   = m / D^(v-w) := by simp [ofDigits_digitsLE_fixed hD hm]
      _   = Nat.ofDigits D (digitsLE_fixed D (m / D^(v-w)) w) := by
              simp [ofDigits_digitsLE_fixed hD hq]

/-- BE bridge: taking `w` MSB digits corresponds to dividing by `D^(v-w)`. -/
private lemma digitsBE_fixed_take_eq_div
  {D m w v : ℕ} (hD : 1 < D) (hm : m < D^v) (hvw : w ≤ v) :
  (digitsBE_fixed D m v).take w =
    digitsBE_fixed D (m / D^(v-w)) w := by
  unfold digitsBE_fixed
  have hl : (digitsLE_fixed D m v).length = v := by
    simp [digitsLE_fixed_length]
  -- `take` on `reverse` becomes `reverse` of `drop (len - w)`
  -- `List.take_reverse` is in `Mathlib.Data.List.Basic`.
  -- Statement: `l.reverse.take n = (l.drop (l.length - n)).reverse`.
  simp [List.take_reverse, hl,
        digitsLE_fixed_drop_eq_div hD hm hvw]

/-- Nat-level prefix characterization for fixed-width BE digits. -/
private lemma digitsBE_fixed_prefix_iff_div
  {D n m w v : ℕ} (hD : 1 < D)
  (hn : n < D^w) (hm : m < D^v) :
  digitsBE_fixed D n w <+: digitsBE_fixed D m v
    ↔ w ≤ v ∧ m / D^(v-w) = n := by
  constructor
  · intro hpre
    have hwv : w ≤ v := by
      have := hpre.length_le
      simpa [digitsBE_fixed_length] using this

    -- Prefix -> take equality on length w
    have ht :
        (digitsBE_fixed D m v).take w = digitsBE_fixed D n w := by
      rcases hpre with ⟨t, ht⟩
      -- take w of both sides; use `take_append` normal form
      -- `take w (A ++ t) = A` when `A.length = w`.
      have hlenA : (digitsBE_fixed D n w).length = w := digitsBE_fixed_length D n w
      -- rewrite, then simplify
      -- `List.take_append` is the standard lemma:
      -- `take n (l₁++l₂) = take n l₁ ++ take (n-l₁.length) l₂`.
      -- With `n = l₁.length`, it collapses to `l₁`.
      calc
        (digitsBE_fixed D m v).take w
            = ((digitsBE_fixed D n w) ++ t).take w := by simp [ht]
        _   = (digitsBE_fixed D n w) := by simp [hlenA]

    -- rewrite take via division bridge
    have hdiv_eq :
        digitsBE_fixed D (m / D^(v-w)) w = digitsBE_fixed D n w := by
      calc
        digitsBE_fixed D (m / D^(v-w)) w
            = (digitsBE_fixed D m v).take w := by
                symm
                exact digitsBE_fixed_take_eq_div hD hm hwv
        _   = digitsBE_fixed D n w := ht

    -- Turn BE equality into LE equality by reversing both sides.
    have hLE :
        digitsLE_fixed D (m / D^(v-w)) w = digitsLE_fixed D n w := by
      -- `digitsBE_fixed = reverse digitsLE_fixed`, so reversing cancels.
      simpa [digitsBE_fixed] using congrArg List.reverse hdiv_eq

    -- Turn LE equality into equality of numbers via `ofDigits_digitsLE_fixed`.
    have hDpos : 0 < D := lt_trans Nat.zero_lt_one hD
    have hq : m / D^(v-w) < D^w := div_pow_lt_pow_of_lt hDpos hm hwv

    have : m / D^(v-w) = n := by
      have h_of := congrArg (Nat.ofDigits D) hLE
      simpa
        [ ofDigits_digitsLE_fixed hD hq
        , ofDigits_digitsLE_fixed hD hn
        ] using h_of

    exact ⟨hwv, this⟩

  · rintro ⟨hwv, hdiv⟩
    -- show prefix by `take_append_drop`
    refine ⟨(digitsBE_fixed D m v).drop w, ?_⟩
    have ht :
        (digitsBE_fixed D m v).take w = digitsBE_fixed D n w := by
      have htake :=
        digitsBE_fixed_take_eq_div hD hm hwv
      simpa [hdiv] using htake
    simpa [ht] using (List.take_append_drop w (digitsBE_fixed D m v))

end BE

/- ========== PUBLIC API ========== -/

/-- Fixed-width, MSB-first digits of `n` base `D`, as `Fin D`. -/
def kraftCodeword {D : ℕ} (hD : 1 < D) (n width : ℕ) : List (Fin D) :=
  (digitsBE_fixed D n width).pmap
    (fun d hd => ⟨d, hd⟩)
    (fun _ hd => digitsBE_fixed_lt_base hD hd)

@[simp]
lemma kraftCodeword_length {D : ℕ} (hD : 1 < D) (n width : ℕ) :
    (kraftCodeword hD n width).length = width := by
  simp [kraftCodeword, digitsBE_fixed_length]

/-- Internal bridge: forgetting `Fin` gives the underlying Nat BE digits. -/
@[simp]
private lemma kraftCodeword_map_val {D : ℕ} (n width : ℕ) (hD : 1 < D) :
    (kraftCodeword hD n width).map (fun x => x.val)
      = digitsBE_fixed D n width := by
  -- general lemma: mapping `val` over `pmap (Fin.mk)` returns the original list
  have map_val_pmap_mk :
      ∀ (xs : List ℕ) (hx : ∀ d ∈ xs, d < D),
        (List.pmap (fun d hd => (⟨d, hd⟩ : Fin D)) xs hx).map (fun x => x.val) = xs := by
    intro xs hx
    induction xs with
    | nil =>
      simp [List.pmap]
    | cons a tl ih =>
      have ha : a < D := hx a (by simp)
      have htl : ∀ d ∈ tl, d < D := by grind
      simp [List.pmap, ih htl]

  unfold kraftCodeword
  simpa using map_val_pmap_mk (digitsBE_fixed D n width)
    (fun _ hd => digitsBE_fixed_lt_base hD hd)

/-- Prefix characterization (MSB-first): prefix iff quotient agrees. -/
lemma kraftCodeword_prefix_iff_div
  {D n m w v : ℕ} (hD : 1 < D)
  (hn : n < D^w) (hm : m < D^v) :
  kraftCodeword hD n w <+: kraftCodeword hD m v
    ↔ w ≤ v ∧ m / D^(v - w) = n := by
  -- reduce prefix on `Fin` lists to prefix on Nat lists
  rw [←List.IsPrefix.gsp_kraft_map_iff Fin.val_injective]
  simp [kraftCodeword_map_val]
  exact digitsBE_fixed_prefix_iff_div hD hn hm

/-- Injectivity under the Kraft bound `n,m < D^w`. -/
lemma kraftCodeword_inj
  {D n m w : ℕ} (hD : 1 < D)
  (hn : n < D^w) (hm : m < D^w)
  (h : kraftCodeword hD n w = kraftCodeword hD m w) :
  n = m := by
  have hpre : kraftCodeword hD n w <+: kraftCodeword hD m w := h ▸ List.prefix_rfl
  simpa using ((kraftCodeword_prefix_iff_div hD hn hm).mp hpre).2.symm

end Nightfall.GSP.Coding.Vendor


/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/










/-!
# Kraft Code Construction: numerator arithmetic

This file provides the interval-arithmetic core for constructing prefix-free codes from length
sequences satisfying Kraft's inequality (converse direction): `kraftNumerator` maps a monotone
length sequence to interval boundaries in base-`D` representation. The companion reordering
lemmas that reduce the general case to this monotone one live in
`ConstructionHelpers.KraftOrder` instead.

## Main definitions

* `kraftNumerator`: Maps a length sequence to interval boundaries in base-D representation.

## Main results

* `kraftNumerator.div_pow_eq_sum`: The key invariant relating numerators to Kraft partial sums.
* `kraftNumerator.add_one_mul_pow_le`: Quantitative separation of two code intervals.
* `kraftNumerator.strictMono`: Numerators increase strictly, ensuring distinct code intervals.
-/


namespace Nightfall.GSP.Coding.Vendor
open InformationTheory

open scoped Real

section Numerator
/-- Generalized interval start function for constructing prefix-free codes over alphabet of size D.

For a monotone length sequence `l`, `kraftNumerator D l n` is chosen so that
`kraftNumerator D l n / D^{l n}` equals the partial Kraft sum `Σ_{k<n} D^{-l k}`. -/
def kraftNumerator (D : ℕ) (l : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (kraftNumerator D l n + 1) * D ^ (l (n + 1) - l n)

/-- `kraftNumerator D l n / D^{l n}` equals the partial Kraft sum `Σ_{k<n} (1/D)^{l k}`.

This is the key invariant that ensures non-overlapping D-adic intervals. -/
lemma kraftNumerator.div_pow_eq_sum {D : ℕ} (hD : 0 < D) {l : ℕ → ℕ} (h_mono : Monotone l) (n : ℕ) :
    (kraftNumerator D l n : ℝ) / D ^ l n = ∑ k ∈ Finset.range n, (1 / D : ℝ) ^ l k := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  induction n with
  | zero =>
    simp [kraftNumerator]
  | succ n ih =>
    simp only [one_div, inv_pow, Finset.sum_range_succ]
    have h_sub :
        (kraftNumerator D l (n + 1) : ℝ) = (kraftNumerator D l n + 1) * D ^ (l (n + 1) - l n) := by
      simp only [kraftNumerator, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    rw [h_sub]
    simp_all only [one_div, inv_pow]
    rw [← ih]
    rw [show l (n + 1) = l n + (l (n + 1) - l n) by rw [Nat.add_sub_of_le (h_mono (Nat.le_succ n))]]
    rw [pow_add]
    field_simp
    simp

/-- Distinct code intervals are quantitatively separated: the interval following `i`, scaled
to the length at `j`, starts no later than the interval at `j`. -/
lemma kraftNumerator.add_one_mul_pow_le {D : ℕ} {l : ℕ → ℕ} (hmono : Monotone l)
    {i j : ℕ} (hij : i < j) :
    (kraftNumerator D l i + 1) * D ^ (l j - l i) ≤ kraftNumerator D l j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst j
      simp [kraftNumerator]
    · have hij' : i < j := by omega
      have hli : l i ≤ l j := hmono hij'.le
      have hlj : l j ≤ l (j + 1) := hmono (Nat.le_succ j)
      have hexp : l (j + 1) - l i = (l j - l i) + (l (j + 1) - l j) := by omega
      calc
        (kraftNumerator D l i + 1) * D ^ (l (j + 1) - l i) =
            ((kraftNumerator D l i + 1) * D ^ (l j - l i)) *
              D ^ (l (j + 1) - l j) := by rw [hexp, pow_add, mul_assoc]
        _ ≤ kraftNumerator D l j * D ^ (l (j + 1) - l j) :=
          Nat.mul_le_mul_right _ (ih hij')
        _ ≤ (kraftNumerator D l j + 1) * D ^ (l (j + 1) - l j) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = kraftNumerator D l (j + 1) := by rw [kraftNumerator]

/-- If `i < j`, dividing the numerator at `j` down to the scale at `i` cannot recover the
numerator at `i`. -/
lemma kraftNumerator.div_pow_ne_of_lt {D : ℕ} {l : ℕ → ℕ} (hD : 0 < D)
    (hmono : Monotone l) {i j : ℕ} (hij : i < j) :
    kraftNumerator D l j / D ^ (l j - l i) ≠ kraftNumerator D l i := by
  intro hdiv
  have hpow : 0 < D ^ (l j - l i) := Nat.pow_pos hD
  have hle : kraftNumerator D l i + 1 ≤
      kraftNumerator D l j / D ^ (l j - l i) :=
    (Nat.le_div_iff_mul_le hpow).2 (kraftNumerator.add_one_mul_pow_le hmono hij)
  omega

/-- Helper: turn the invariant + `< 1` into the numeric bound `A n < D^(lNat n)`. -/
lemma kraftNumerator.lt_pow_of_sum_range_lt_one
    {D : ℕ} (hD : 0 < D) {lNat : ℕ → ℕ} (hmono : Monotone lNat)
    {n : ℕ}
    (h_sum_lt1 : (∑ t ∈ Finset.range n, (1 / D : ℝ) ^ lNat t) < 1) :
    kraftNumerator D lNat n < D ^ lNat n := by
  have hD_pos_real : (0 : ℝ) < D := by exact_mod_cast hD

  have h_eq :
      (kraftNumerator D lNat n : ℝ) / (D : ℝ) ^ lNat n
        = ∑ t ∈ Finset.range n, (1 / D : ℝ) ^ lNat t :=
    kraftNumerator.div_pow_eq_sum hD hmono n

  have hden : 0 < (D : ℝ) ^ lNat n := by positivity
  have hdivlt : (kraftNumerator D lNat n : ℝ) / (D : ℝ) ^ lNat n < 1 := by
    simpa [h_eq] using h_sum_lt1

  have hlt_real : (kraftNumerator D lNat n : ℝ) < (D : ℝ) ^ lNat n := by
    -- `a/b < 1` with `0<b` gives `a < b`
    exact (div_lt_one hden).1 hdivlt

  -- cast back to `ℕ`
  exact_mod_cast hlt_real

lemma kraftNumerator.bound {D : ℕ} {l : ℕ → ℕ} (h_mono : Monotone l) (hD : 0 < D)
  (h_prefix_lt_one : ∀ n, (∑ k < n, (1 / D : ℝ) ^ l k) < 1) :
    ∀ n, kraftNumerator D l n < D ^ l n := by
  intro n
  have h_range : (∑ k ∈ Finset.range n, (1 / (D : ℝ)) ^ l k) < 1 := by
    simpa [<-Nat.Iio_eq_range] using h_prefix_lt_one n
  exact kraftNumerator.lt_pow_of_sum_range_lt_one hD h_mono h_range

/-- `kraftNumerator D l` is strictly increasing as soon as `D > 0`.

In particular it is `StrictMono` under the standing assumption `1 < D`. -/
lemma kraftNumerator.strictMono {D : ℕ} {l : ℕ → ℕ} (hD : 0 < D) :
    StrictMono (kraftNumerator D l) := by
  -- it suffices to show `A n < A (n+1)` for all `n`
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  -- unfold the successor clause
  simp [kraftNumerator]
  -- let `p = D^(...)`, which is positive since `D>0`
  have hp : 0 < D ^ (l (n + 1) - l n) := Nat.pow_pos hD
  -- `A n < A n + 1 ≤ (A n + 1) * p`
  exact lt_of_lt_of_le (Nat.lt_add_one _) (Nat.le_mul_of_pos_right _ hp)

end Numerator

end Nightfall.GSP.Coding.Vendor


/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/





/-!
# Extension of Finite Sequences

This file provides utilities for extending finite length sequences to infinite ones.

## Main definitions

* `extShift`: Extends a length sequence on `Fin k` to a monotone sequence on `ℕ`.

## Main results

* `extShift_eq`: Simp lemma showing `extShift` agrees with the original function on `Fin k`.
* `extShift_monotone`: The extended sequence is monotone if the original is.
-/


namespace Nightfall.GSP.Coding.Vendor
open InformationTheory

/-- Extends a finite length sequence `l : Fin k → ℕ` to all naturals by continuing
monotonically after the last element. For `n < k`, returns `l(n)`. For `n ≥ k`,
returns `lastL + s + (n - k + 1)`, where `lastL` is typically `l(k-1)` and `s` is a step size. -/
def extShift {k : ℕ} (lastL s : ℕ) (l : Fin k → ℕ) (n : ℕ) : ℕ :=
  if h : n < k then l ⟨n, h⟩ else lastL + s + (n - k + 1)

@[simp] lemma extShift_eq {k : ℕ} (l : Fin k → ℕ) (lastL s : ℕ) (i : Fin k) :
    extShift lastL s l i = l i := by
  -- `i.val < k` so we take the `if`-true branch, and `Fin.eta` cleans the subtype
  simp [extShift, i.isLt, Fin.eta]

lemma extShift_monotone (k : ℕ) (l : Fin k → ℕ) (hmono : Monotone l) (hk : k ≠ 0) (s : ℕ) :
    Monotone (extShift (l ⟨k - 1, Nat.pred_lt (by simpa using hk : k.sub 0 ≠ 0)⟩) s l) := by
  intro i j hij
  simp only [extShift]
  split_ifs with hi hj
  · exact hmono hij
  · have hlast := hmono (show (⟨i, hi⟩ : Fin k) ≤
        ⟨k - 1, Nat.pred_lt (by simpa using hk : k.sub 0 ≠ 0)⟩ from Nat.le_pred_of_lt hi)
    grind
  · grind
  · grind

end Nightfall.GSP.Coding.Vendor


/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/






/-!
# Kraft Sum Helpers

This file provides helper lemmas for working with Kraft sums.

## Main results

* `sum_range_lt_one_of_sum_range_le_one`: If a sum over `k` terms is `≤ 1`, then proper prefix
  sums are `< 1`.
* `prefix_sum_lt_one_of_tsum_le_one`: From summability and `tsum ≤ 1`, every finite prefix sum
  is `< 1`.
* `prefix_sum_lt_one_of_fin_sum_le_one`: Variant for finite sums indexed by `Fin k`.
-/


namespace Nightfall.GSP.Coding.Vendor
open InformationTheory

section Sum

/-- A proper prefix of a nonnegative finite sum bounded by `1` is strictly below `1` when its
first omitted term is positive. -/
lemma sum_range_lt_one_of_sum_range_le_one
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) {k n : ℕ} (hfn : 0 < f n) (hnk : n < k)
    (h_le : (∑ t ∈ Finset.range k, f t) ≤ 1) :
    (∑ t ∈ Finset.range n, f t) < 1 :=
  (Finset.sum_lt_sum_of_subset (Finset.range_mono hnk.le) (Finset.mem_range.mpr hnk)
      (by simp) hfn fun i _ _ => hf i).trans_le h_le

/-- From `Summable` + `tsum ≤ 1`, every proper finite prefix sum is `< 1`. -/
lemma prefix_sum_lt_one_of_tsum_le_one
    {D : ℕ} (hD : 1 < D)
    {l : ℕ → ℕ}
    (h_summable : Summable (fun n => (1 / D : ℝ) ^ l n))
    (h_sum_le_one : ∑' n, (1 / D : ℝ) ^ l n ≤ 1) :
    ∀ n, (∑ k < n, (1 / D : ℝ) ^ l k) < 1 := by
  intro n
  have h_pos : (0 : ℝ) < 1 / D :=
    one_div_pos.mpr (by exact_mod_cast Nat.zero_lt_of_lt hD)

  have h_le : (∑ k ∈ Finset.range (n+1), (1 / D : ℝ) ^ l k) ≤ 1 := by
    -- `range n ⊆ range (n+1)` and term is nonneg, so sum over n+1 ≥ sum over n,
    -- but we need ≤1, so just prove directly via `sum_le_tsum` with `n+1`
    have h_le_tsum' :
        (∑ k ∈ Finset.range (n+1), (1 / D : ℝ) ^ l k) ≤ ∑' k, (1 / D : ℝ) ^ l k :=
      Summable.sum_le_tsum _ (fun _ _ => by positivity) h_summable
    exact le_trans h_le_tsum' h_sum_le_one

  simpa [Nat.Iio_eq_range] using
    sum_range_lt_one_of_sum_range_le_one (fun i => (pow_pos h_pos (l i)).le)
      (pow_pos h_pos (l n)) (Nat.lt_succ_self n) h_le

lemma prefix_sum_lt_one_of_fin_sum_le_one
    {D k : ℕ} (hD : 1 < D)
    {l : ℕ → ℕ}
    (h_sum : (∑ i : Fin k, (1 / (D : ℝ)) ^ l i.val) ≤ 1) :
    ∀ i : Fin k,
      (∑ t ∈ Finset.range i.val, (1 / D : ℝ) ^ l t) < 1 := by
  intro i
  refine sum_range_lt_one_of_sum_range_le_one (fun t => ?_) (by positivity) i.isLt ?_
  · positivity
  · -- rewrite `h_sum` from a `Fin`-sum to a `range`-sum
    have h_eq : (∑ j : Fin k, (1 / (D : ℝ)) ^ l j)
     = (∑ t ∈ Finset.range k, (1 / (D : ℝ)) ^ l t) := by
      simpa using (Fin.sum_univ_eq_sum_range (n := k) (fun t : ℕ => (1 / (D : ℝ)) ^ l t))
    simp_all

end Sum

end Nightfall.GSP.Coding.Vendor

/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/



















/-!
# Constructive Converse of Kraft's Inequality

This file provides the constructive proof that for any monotone sequence of lengths satisfying
the Kraft condition, a prefix-free code with those lengths exists.

## Structure

1. **Construction Core (`Construction`)**:
   The algorithmic engine. It assumes the index is `ℕ` and the prefix sums are strictly `< 1`.
   It constructs integer intervals and converts them to base-`D` digits.

2. **Concrete Theorems (`Nat` and `Fin`)**:
   - **Infinite (`ℕ`)**: Reduces `∑' ≤ 1` to the strict prefix condition (since adding a term to
     a prefix ≥ 1 would exceed 1).
   - **Finite (`Fin k`)**: The most delicate case. A sum of *exactly* 1 cannot be extended to an
     infinite series without exceeding 1. We handle this by extending the lengths to `ℕ` (via
     `ExtShift`), running the core engine, and restricting back to `Fin k`.

3. **General API (`General`)**:
   Wrappers that accept arbitrary index types (via equivalence to `ℕ` or `Fin k`) and arbitrary
   alphabets.

## Main Results

- `exists_code`: **The converse of Kraft's inequality**, the textbook statement — arbitrary
  index and alphabet types, no monotonicity hypothesis on the lengths.
- `exists_code_nat`, `exists_code_fin`: the `Monotone l` special cases for `l : ℕ → ℕ` and
  `l : Fin k → ℕ` respectively that `exists_code` reduces to, after reordering indices by length
  (`exists_equiv_nat_monotone_of_summable`/`exists_equiv_fin_monotone` in
  `ConstructionHelpers.KraftOrder`).
  Not themselves the textbook statement — the monotonicity is an artifact of the construction,
  not a real restriction — but exposed since `Monotone l` is sometimes already in hand.
-/


namespace Nightfall.GSP.Coding.Vendor
open InformationTheory

open scoped Real
open Nat

variable {D : ℕ}

/-! ### 1. Construction Core
Logic for converting strict prefix bounds into valid prefix-free codes. -/

section Construction

private lemma kraftCodeword_injective_of_A_injective
    {I : Type*} {l : I → ℕ} {A : I → ℕ}
    (hD : 1 < D)
    (hA_bound : ∀ i, A i < D ^ l i)
    (hA_inj : Function.Injective A) :
    Function.Injective (fun i : I => kraftCodeword hD (A i) (l i)) := by
  intro i j hij
  have hlen : l i = l j := by
    simpa using congrArg List.length hij
  have hA_eq : A i = A j := by
    refine kraftCodeword_inj hD (hA_bound i) ?_ ?_
    · simpa [hlen] using hA_bound j
    · simpa [hlen] using hij
  exact hA_inj hA_eq

/-- A sufficient condition for prefix-freeness based on the underlying integer values.
If two codes are generated by `kraftCodeword`, they are prefix-free if their integer values
satisfy a specific separation property involving division. -/
private lemma prefixFree_of_div_separated
    {I : Type*}
    {l : I → ℕ} {A : I → ℕ}
    (hD : 1 < D)
    (h_bound : ∀ i, A i < D ^ l i)
    (h_sep : ∀ {i j}, i ≠ j → ¬ (l i ≤ l j ∧ A j / D ^ (l j - l i) = A i)) :
    IsPrefixFree (Set.range (fun i : I => kraftCodeword hD (A i) (l i))) := by
  intro x hx y hy hpre
  rcases hx with ⟨i, rfl⟩
  rcases hy with ⟨j, rfl⟩
  by_cases hij : i = j
  · subst hij
    rfl
  · obtain ⟨hle, hdiv⟩ :=
      (kraftCodeword_prefix_iff_div hD (h_bound i) (h_bound j)).1 hpre
    exact (h_sep hij ⟨hle, hdiv⟩).elim

private theorem exists_code_from_A
    {I : Type*}
    (hD : 1 < D)
    {l : I → ℕ} {A : I → ℕ}
    (hA_bound : ∀ i, A i < D ^ l i)
    (hA_inj : Function.Injective A)
    (h_sep : ∀ {i j}, i ≠ j → ¬ (l i ≤ l j ∧ A j / D ^ (l j - l i) = A i)) :
    ∃ w : I → List (Fin D),
      Function.Injective w ∧
      IsPrefixFree (Set.range w) ∧
      ∀ i, (w i).length = l i := by
  let w : I → List (Fin D) := fun i => kraftCodeword hD (A i) (l i)
  refine ⟨w, ?_, ?_, ?_⟩ <;> simp [w]
  · simpa using (kraftCodeword_injective_of_A_injective hD hA_bound hA_inj)
  · simpa using (prefixFree_of_div_separated hD hA_bound h_sep)


end Construction

section Fin

/-- The converse for **finite** sequences (`Fin k`).
This handles the tight boundary case where `∑ = 1`. We cannot simply embed into `ℕ` and use
the infinite theorem because extending a sum of 1 with zeroes is impossible for `D > 1`.
Instead, we extend the length sequence to `ℕ` artificially, run the construction, and restrict
back. -/
theorem exists_code_fin
    (hD : 1 < D) {k : ℕ}
    {l : Fin k → ℕ} (h_mono : Monotone l)
    (h_sum : (∑ i, (1 / D : ℝ) ^ l i) ≤ 1) :
    ∃ w : Fin k → List (Fin D),
      Function.Injective w ∧
      IsPrefixFree (Set.range w) ∧
      ∀ i, (w i).length = l i := by
  by_cases hk : k = 0
  · subst k
    refine ⟨?_, ?_, ?_, ?_⟩ <;> try (exact fun x => Fin.elim0 x)
    · intro a ⟨i, _⟩ _ ⟨j, _⟩
      exact Fin.elim0 i

  -- 1) extend lengths to ℕ
  let lastL := l ⟨k - 1, by omega⟩
  let lNat := extShift lastL 0 l
  have hmonoNat : Monotone lNat := extShift_monotone k l h_mono hk 0
  have h_sumNat : (∑ i : Fin k, (1 / D : ℝ) ^ lNat i.val) ≤ 1 := by
    simpa [lNat] using h_sum

  -- 2) define A₀ on ℕ and restrict it to Fin k
  let A₀ : ℕ → ℕ := kraftNumerator D lNat
  have hD_pos : 0 < D := Nat.zero_lt_of_lt hD
  have hA0_strict : StrictMono A₀ := by
    simpa [A₀] using (kraftNumerator.strictMono (l := lNat) hD_pos)

  let AFin : Fin k → ℕ := fun i => A₀ i.val

  -- 3) bound on AFin
  have hAFin_bound : ∀ i : Fin k, AFin i < D ^ l i := by
    intro i
    have h_pref_lt1 :
        (∑ t ∈ Finset.range i.val, (1 / D : ℝ) ^ lNat t) < 1 :=
      prefix_sum_lt_one_of_fin_sum_le_one hD h_sumNat i
    -- this gives: A₀ i.val < D ^ lNat i.val; rewrite lNat i.val = l i
    simpa [AFin, A₀, lNat] using
      (kraftNumerator.lt_pow_of_sum_range_lt_one hD_pos hmonoNat h_pref_lt1)

  -- 4) injectivity of AFin
  have hAFin_inj : Function.Injective AFin := by
    intro i j hij
    apply Fin.ext
    exact hA0_strict.injective hij

  -- 5) separation on Fin k, reduced to the ℕ separation lemma
  have hAFin_sep :
      ∀ {i j : Fin k}, i ≠ j →
        ¬ (l i ≤ l j ∧ AFin j / D ^ (l j - l i) = AFin i) := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · -- i.val < j.val: use separation on ℕ for A₀ = kraftNumerator D lNat
      have hsepNat :
          A₀ j.val / D ^ (lNat j.val - lNat i.val) ≠ A₀ i.val :=
        kraftNumerator.div_pow_ne_of_lt (D := D) (l := lNat) hD_pos hmonoNat hlt
      -- rewrite lNat back to l on indices < k, and AFin/A₀
      rintro ⟨-, hdiv⟩
      exact hsepNat (by simpa [AFin, A₀, lNat, extShift, i.isLt, j.isLt] using hdiv)
    · exact (hij (Fin.ext heq)).elim
    · -- i.val > j.val: monotone forces equal lengths, then strictMono contradicts i≠j
      rintro ⟨hle, hdiv⟩
      have hjle : j ≤ i := le_of_lt (Fin.lt_def.2 hgt)
      have hlen_le : l j ≤ l i := h_mono hjle
      have hlen_eq : l i = l j := le_antisymm hle hlen_le
      have : AFin j = AFin i := by
        -- hdiv : AFin j / D^(l j - l i) = AFin i, but l j - l i = 0
        have : l j - l i = 0 := by simp [hlen_eq]
        simpa [this] using hdiv
      exact (Nat.ne_of_lt hgt) (hA0_strict.injective this)

  -- 6) single call builds w + inj + prefixfree + lengths
  simpa [AFin] using
    (exists_code_from_A hD hAFin_bound hAFin_inj (by
        intro i j hij
        exact hAFin_sep hij))

end Fin
end Nightfall.GSP.Coding.Vendor

namespace Nightfall.GSP.Coding.Vendor
open InformationTheory
open scoped BigOperators

/-- Finite binary Kraft sufficiency for arbitrary prescribed nonnegative lengths.
The order is chosen only from the lengths; no distinctness assumption is used. -/
theorem exists_finite_binary_code {I : Type} [Fintype I] (l : I → ℕ)
    (h_sum : (∑ i, (1 / 2 : ℝ) ^ l i) ≤ 1) :
    ∃ w : I → List (Fin 2), Function.Injective w ∧
      IsPrefixFree (Set.range w) ∧ ∀ i, (w i).length = l i := by
  classical
  let e₀ : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let e : Fin (Fintype.card I) ≃ I := (Tuple.sort (l ∘ e₀)).trans e₀
  have hm : Monotone (l ∘ e) := by
    simpa [e, Function.comp_assoc] using Tuple.monotone_sort (l ∘ e₀)
  have hs : (∑ i : Fin (Fintype.card I), (1 / 2 : ℝ) ^ (l ∘ e) i) ≤ 1 :=
    (Equiv.sum_comp e (fun i => (1 / 2 : ℝ) ^ l i)).trans_le h_sum
  obtain ⟨w, hi, hp, hl⟩ := exists_code_fin (D := 2) (by decide) hm hs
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
end Nightfall.GSP.Coding.Vendor
