import GEMixGreedy

/-! Theorem 5.6, stage 1 (`eq:stage1`). The algorithm prepares `∑_a |a⟩|ψ_a⟩` with
`‖ψ_a‖² = π_a`; with unit vectors `ψ̂_a` its normalized effect `K̂_ab = ⟨a,ψ̂_a|M|b,ψ̂_b⟩` is
an effect on `ℂ^ι` and its Gram matrix is `Q_ab = √(π_a π_b) K̂_ab` (`gram`). For a noninjective
label map `ℓ`, group the orthogonal branch vectors by common label, absorbing the piece's
translation signs: the label-level effect is the compression of `K̂` by the contraction
`M_{a,v} = [ℓ a = v] σ_a √(π_a / (ℓ_*π)_v)`, with weights `ℓ_*π`, and under the piece the
acceptance is exactly the one-query acceptance on labels. Theorem 4.2's read rule for
`(ℓ, π)` (it depends only on `ℓ_*π`) with one representative original coordinate per
selected label then gives `Var(g | x_S, w) ≤ η` for every piece and every transcript. -/

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.StructuralInformation.T2UniformParseval

section Gram
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Gram matrix `Q_ab = √(π_a π_b) K̂_ab`. -/
noncomputable def gram (pw : ι → ℝ) (Kh : ι → ι → ℂ) (a b : ι) : ℂ :=
  ((Real.sqrt (pw a * pw b) : ℝ) : ℂ) * Kh a b

theorem qform_gram_eq (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a) (Kh : ι → ι → ℂ) (z : ι → ℂ) :
    qform (gram pw Kh) z = qform Kh (fun a => ((Real.sqrt (pw a) : ℝ) : ℂ) * z a) := by
  unfold qform gram
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [Real.sqrt_mul (hpw a), star_mul', Complex.ofReal_mul]
  have h : star (((Real.sqrt (pw a)) : ℝ) : ℂ) = ((Real.sqrt (pw a) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [h]
  ring

theorem gram_isPiEffect (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a) (Kh : ι → ι → ℂ)
    (hK : IsEffect Kh) : IsPiEffect (gram pw Kh) pw where
  herm := by
    intro a b
    unfold gram
    rw [hK.herm a b, star_mul', mul_comm (pw b) (pw a)]
    have h : star (((Real.sqrt (pw a * pw b)) : ℝ) : ℂ) = ((Real.sqrt (pw a * pw b) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [h]
  nonneg := by
    intro z
    rw [qform_gram_eq pw hpw]
    exact hK.nonneg _
  le := by
    intro z
    rw [qform_gram_eq pw hpw]
    refine le_trans (hK.le_one _) (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro a _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hpw a)]

end Gram

section Labels
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical

/-- Query weights pushed forward to labels, `ℓ_*π`. -/
noncomputable def pushV (ℓ : ι → V) (pw : ι → ℝ) : V → ℝ := sliceMass ℓ pw

/-- The label-grouping contraction, translation signs absorbed. -/
noncomputable def groupMat (ℓ : ι → V) (pw : ι → ℝ) (σ : ι → ℝ) (a : ι) (v : V) : ℂ :=
  if ℓ a = v then ((σ a * Real.sqrt (pw a / pushV ℓ pw v) : ℝ) : ℂ) else 0

theorem pushV_nonneg (ℓ : ι → V) (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a) (v : V) :
    0 ≤ pushV ℓ pw v :=
  slice_nonneg ℓ pw hpw v

theorem pushV_total (ℓ : ι → V) (pw : ι → ℝ) : ∑ v, pushV ℓ pw v = ∑ a, pw a := by
  unfold pushV sliceMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  simp

theorem mass_le_pushV (ℓ : ι → V) (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a) (a : ι) :
    pw a ≤ pushV ℓ pw (ℓ a) := by
  unfold pushV sliceMass
  have h := Finset.single_le_sum
    (f := fun b : ι => if ℓ b = ℓ a then pw b else 0)
    (fun b _ => by
      split_ifs
      · exact hpw b
      · exact le_rfl) (Finset.mem_univ a)
  rw [if_pos rfl] at h
  exact h

theorem sum_fiber (ℓ : ι → V) (f : ι → ℝ) :
    ∑ a, f a = ∑ v : V, ∑ a, if ℓ a = v then f a else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  simp

theorem groupMat_contraction (ℓ : ι → V) (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a) (σ : ι → ℝ)
    (hσ : ∀ a, σ a * σ a = 1) (x : V → ℂ) :
    ∑ a, ‖mapVec (groupMat ℓ pw σ) x a‖ ^ 2 ≤ ∑ v, ‖x v‖ ^ 2 := by
  have hmv : ∀ a, mapVec (groupMat ℓ pw σ) x a =
      ((σ a * Real.sqrt (pw a / pushV ℓ pw (ℓ a)) : ℝ) : ℂ) * x (ℓ a) := by
    intro a
    unfold mapVec groupMat
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  have hn : ∀ a, ‖mapVec (groupMat ℓ pw σ) x a‖ ^ 2 =
      pw a / pushV ℓ pw (ℓ a) * ‖x (ℓ a)‖ ^ 2 := by
    intro a
    rw [hmv, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (div_nonneg (hpw a) (pushV_nonneg ℓ pw hpw _))]
    have h1 : σ a ^ 2 = 1 := by rw [sq]; exact hσ a
    rw [h1, one_mul]
  rw [Finset.sum_congr rfl (fun a _ => hn a), sum_fiber ℓ]
  apply Finset.sum_le_sum
  intro v _
  have hterm : ∀ a, (if ℓ a = v then pw a / pushV ℓ pw (ℓ a) * ‖x (ℓ a)‖ ^ 2 else 0) =
      (if ℓ a = v then pw a else 0) * (‖x v‖ ^ 2 / pushV ℓ pw v) := by
    intro a
    split_ifs with h
    · rw [h]
      ring
    · simp
  have hp : (∑ a, if ℓ a = v then pw a else 0) = pushV ℓ pw v := rfl
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_mul, hp]
  by_cases h0 : pushV ℓ pw v = 0
  · rw [h0, zero_mul]
    positivity
  · have e : pushV ℓ pw v * (‖x v‖ ^ 2 / pushV ℓ pw v) = ‖x v‖ ^ 2 := by field_simp
    rw [e]

/-- The label-level effect of the piece with signs `σ`. -/
noncomputable def labelEffect (ℓ : ι → V) (pw : ι → ℝ) (σ : ι → ℝ) (Kh : ι → ι → ℂ) :
    V → V → ℂ :=
  compress (groupMat ℓ pw σ) Kh

theorem labelEffect_isEffect (ℓ : ι → V) (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a) (σ : ι → ℝ)
    (hσ : ∀ a, σ a * σ a = 1) (Kh : ι → ι → ℂ) (hK : IsEffect Kh) :
    IsEffect (labelEffect ℓ pw σ Kh) :=
  compress_isEffect hK (groupMat_contraction ℓ pw hpw σ hσ)

/-- Summand of the coordinate-level acceptance. -/
noncomputable def termL (ℓ : ι → V) (pw : ι → ℝ) (σ : ι → ℝ) (Kh : ι → ι → ℂ)
    (s : AddChar V ℂ) (a b : ι) : ℝ :=
  σ a * σ b * (Real.sqrt (pw a) * Real.sqrt (pw b)) * (Kh a b).re * sign s (ℓ a + ℓ b)

theorem termL_eq (ℓ : ι → V) (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a) (σ : ι → ℝ)
    (Kh : ι → ι → ℂ) (s : AddChar V ℂ) (a b : ι) (u v : V) :
    Real.sqrt (pushV ℓ pw u * pushV ℓ pw v) *
        (star (groupMat ℓ pw σ a u) * Kh a b * groupMat ℓ pw σ b v).re * sign s (u + v) =
      if ℓ a = u then (if ℓ b = v then termL ℓ pw σ Kh s a b else 0) else 0 := by
  by_cases ha : ℓ a = u
  · by_cases hb : ℓ b = v
    · subst ha
      subst hb
      rw [if_pos rfl, if_pos rfl]
      unfold groupMat
      rw [if_pos rfl, if_pos rfl, term_real, Real.sqrt_mul (pushV_nonneg ℓ pw hpw _)]
      have e1 := sqrt_mass (pushV ℓ pw (ℓ a)) (pw a) (hpw a) (mass_le_pushV ℓ pw hpw a)
      have e2 := sqrt_mass (pushV ℓ pw (ℓ b)) (pw b) (hpw b) (mass_le_pushV ℓ pw hpw b)
      unfold termL
      rw [← e1, ← e2]
      ring
    · simp [groupMat, hb]
  · simp [groupMat, ha]

theorem gram_self_sum (ℓ : ι → V) (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a) (σ : ι → ℝ)
    (hσ : ∀ a, σ a * σ a = 1) (u : V) :
    ∑ a, star (groupMat ℓ pw σ a u) * groupMat ℓ pw σ a u =
      ((pushV ℓ pw u / pushV ℓ pw u : ℝ) : ℂ) := by
  have hterm : ∀ a, star (groupMat ℓ pw σ a u) * groupMat ℓ pw σ a u =
      (((if ℓ a = u then pw a else 0) / pushV ℓ pw u : ℝ) : ℂ) := by
    intro a
    unfold groupMat
    split_ifs with h
    · have hs : star (((σ a * Real.sqrt (pw a / pushV ℓ pw u)) : ℝ) : ℂ) =
          ((σ a * Real.sqrt (pw a / pushV ℓ pw u) : ℝ) : ℂ) := Complex.conj_ofReal _
      rw [hs, ← Complex.ofReal_mul]
      congr 1
      have hq : 0 ≤ pw a / pushV ℓ pw u := div_nonneg (hpw a) (pushV_nonneg ℓ pw hpw u)
      calc σ a * Real.sqrt (pw a / pushV ℓ pw u) * (σ a * Real.sqrt (pw a / pushV ℓ pw u)) =
          (σ a * σ a) * (Real.sqrt (pw a / pushV ℓ pw u) * Real.sqrt (pw a / pushV ℓ pw u)) := by
            ring
        _ = pw a / pushV ℓ pw u := by rw [hσ, one_mul, Real.mul_self_sqrt hq]
    · simp
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  rw [← Complex.ofReal_sum, ← Finset.sum_div]
  rfl

theorem padding_zero (ℓ : ι → V) (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a) (σ : ι → ℝ)
    (hσ : ∀ a, σ a * σ a = 1) (u v : V) :
    ((Real.sqrt (pushV ℓ pw u * pushV ℓ pw v) : ℂ) *
      (((1 / 2 : ℝ) : ℂ) * ((if u = v then 1 else 0) -
        ∑ a, star (groupMat ℓ pw σ a u) * groupMat ℓ pw σ a v))) = 0 := by
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl, gram_self_sum ℓ pw hpw σ hσ u,
      Real.sqrt_mul_self (pushV_nonneg ℓ pw hpw u)]
    by_cases h0 : pushV ℓ pw u = 0
    · rw [h0]
      simp
    · rw [div_self h0]
      simp
  · have hz : ∑ a, star (groupMat ℓ pw σ a u) * groupMat ℓ pw σ a v = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      unfold groupMat
      by_cases h1 : ℓ a = u
      · have h2 : ¬ ℓ a = v := fun h => huv (h1.symm.trans h)
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, star_zero, zero_mul]
    rw [if_neg huv, hz]
    simp

/-- **Label grouping.** Under the piece with signs `σ`, the acceptance of the original
algorithm equals the one-query acceptance on labels with weights `ℓ_*π` and the label-level
effect. -/
theorem label_accept (ℓ : ι → V) (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a) (σ : ι → ℝ)
    (hσ : ∀ a, σ a * σ a = 1) (Kh : ι → ι → ℂ) (s : AddChar V ℂ) :
    accept (gram pw Kh) (coord ℓ σ s) =
      centeredAcceptance (pushV ℓ pw) (labelEffect ℓ pw σ Kh) s := by
  have hL : accept (gram pw Kh) (coord ℓ σ s) = ∑ a, ∑ b, termL ℓ pw σ Kh s a b := by
    unfold accept
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    unfold coord gram termL
    rw [Complex.re_ofReal_mul, Real.sqrt_mul (hpw a), ← Nightfall.StructuralInformation.T2UniformParseval.sign_mul
      (fun y => binary_add_self_zero y) s]
    ring
  have hR : centeredAcceptance (pushV ℓ pw) (labelEffect ℓ pw σ Kh) s =
      ∑ a, ∑ b, termL ℓ pw σ Kh s a b := by
    unfold centeredAcceptance labelEffect compress
    have hterm : ∀ u v : V,
        ((Real.sqrt (pushV ℓ pw u * pushV ℓ pw v) : ℂ) *
          ((∑ a, ∑ b, star (groupMat ℓ pw σ a u) * Kh a b * groupMat ℓ pw σ b v) +
            ((1 / 2 : ℝ) : ℂ) * ((if u = v then 1 else 0) -
              ∑ a, star (groupMat ℓ pw σ a u) * groupMat ℓ pw σ a v))).re * sign s (u + v) =
        ∑ a, ∑ b, (if ℓ a = u then (if ℓ b = v then termL ℓ pw σ Kh s a b else 0) else 0) := by
      intro u v
      rw [mul_add, padding_zero ℓ pw hpw σ hσ u v, add_zero, Complex.re_ofReal_mul,
        Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      rw [Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      exact termL_eq ℓ pw hpw σ Kh s a b u v
    simp only [hterm]
    rw [sum4_swap]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    exact collapse2 _ _ _
  rw [hL, hR]

/-- Acceptance of the original algorithm under a piece, as a function of the secret. -/
noncomputable def gPiece (ℓ : ι → V) (pw : ι → ℝ) (Kh : ι → ι → ℂ) (σ : ι → ℝ)
    (s : AddChar V ℂ) : ℝ :=
  accept (gram pw Kh) (coord ℓ σ s)

/-- **Stage 1 (`eq:stage1`).** There is one set `S` of original coordinates, depending only on
`ℓ` and `π`, with `|S| ≤ dim span ℓ(ι)` and `|S| ≤ H₂(ℓ_*π)/(2η)`, such that for every
effect, every piece (translation signs `σ = ±1`) and every transcript, the posterior variance
of the acceptance given the reads of `S` within the piece is at most `η`. -/
theorem stage1 (ℓ : ι → V) (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a, pw a = 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset ι, (∀ j ∈ S, 0 < pw j) ∧
      S.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ℓ)) ∧
      (S.card : ℝ) ≤ entropy (pushV ℓ pw) / (2 * η * Real.log 2) ∧
      ∀ Kh : ι → ι → ℂ, IsEffect Kh → ∀ σ : ι → ℝ, (∀ a, σ a * σ a = 1) →
        ∀ s0 : AddChar V ℂ,
          postVar (Submodule.span (ZMod 2) (ℓ '' (S : Set ι))) (gPiece ℓ pw Kh σ) s0 ≤ η := by
  haveI : Module.Finite (ZMod 2) V := module_finite
  haveI : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hpw1
  have hw : ∀ v, 0 ≤ pushV ℓ pw v := pushV_nonneg ℓ pw hpw
  have hw1 : ∑ v, pushV ℓ pw v = 1 := by rw [pushV_total, hpw1]
  obtain ⟨SV, hsupp, hrank, hent, hstop⟩ := one_query_read_rule (pushV ℓ pw) hw hw1 η hη
  -- a representative original coordinate of positive weight for each selected label
  have hrep : ∀ v ∈ SV, ∃ a, ℓ a = v ∧ 0 < pw a := by
    intro v hv
    have hpos := hsupp v hv
    unfold pushV sliceMass at hpos
    have h' : ∑ _a : ι, (0 : ℝ) < ∑ a, (if ℓ a = v then pw a else 0) := by
      rw [Finset.sum_const_zero]
      exact hpos
    obtain ⟨a, -, ha⟩ := Finset.exists_lt_of_sum_lt h'
    by_cases hav : ℓ a = v
    · rw [if_pos hav] at ha
      exact ⟨a, hav, ha⟩
    · rw [if_neg hav] at ha
      exact absurd ha (lt_irrefl 0)
  let rep : V → ι := fun v => if h : ∃ a, ℓ a = v ∧ 0 < pw a then Classical.choose h else
    Classical.arbitrary ι
  have hrep_spec : ∀ v ∈ SV, ℓ (rep v) = v ∧ 0 < pw (rep v) := by
    intro v hv
    have h := hrep v hv
    simp only [rep, dif_pos h]
    exact Classical.choose_spec h
  refine ⟨SV.image rep, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    exact (hrep_spec v hv).2
  · refine le_trans Finset.card_image_le (le_trans hrank ?_)
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    intro v hv
    have hpos : 0 < pushV ℓ pw v := hv
    unfold pushV sliceMass at hpos
    by_contra hnot
    have : ∀ a, (if ℓ a = v then pw a else 0) = 0 := by
      intro a
      rw [if_neg]
      intro h
      exact hnot ⟨a, h⟩
    rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_const_zero] at hpos
    exact lt_irrefl 0 hpos
  · refine le_trans ?_ hent
    exact_mod_cast Finset.card_image_le
  · intro Kh hK σ hσ s0
    have hspan : Submodule.span (ZMod 2) (ℓ '' ((SV.image rep : Finset ι) : Set ι)) =
        Submodule.span (ZMod 2) (SV : Set V) := by
      congr 1
      ext v
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨a, ⟨u, hu, rfl⟩, rfl⟩
        rw [(hrep_spec u hu).1]
        exact hu
      · intro hv
        exact ⟨rep v, ⟨v, hv, rfl⟩, (hrep_spec v hv).1⟩
    rw [hspan]
    have hfun : gPiece ℓ pw Kh σ = acceptance (pushV ℓ pw) (labelEffect ℓ pw σ Kh) := by
      funext s
      exact label_accept ℓ pw hpw σ hσ Kh s
    rw [hfun]
    exact posterior_variance_le (pushV ℓ pw) hw hw1 η hη _ hstop _
      (labelEffect_isEffect ℓ pw hpw σ hσ Kh hK) s0

end Labels

end Nightfall.GEv6.Mix
