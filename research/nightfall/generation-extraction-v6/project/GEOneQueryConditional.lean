import GEOneQueryReadRule
import GEOneQueryEffect

/-! Section 4.2 (`thm:onequery`), conditional form and assembly. The secret is a binary
character `s` of `V` (`χ_a(s) = s a = ±1`). After reading the original labels in `S`, the
secrets consistent with the transcript of `s₀` are exactly `post L s₀ t = s₀ · (t ∘ mk)`,
`t` a character of `V ⧸ L`, `L = span S`, each once. On that posterior the acceptance
probability of a one-query algorithm with effect `0 ⪯ K ⪯ I` and query distribution `π`
equals `1/2` plus the one-query acceptance on `V ⧸ L` with pushed-forward weights `π̄` and
the compressed centered effect `M† (K - I/2) M`, where `M` is the transcript-twisted class
contraction `M_{a,c} = [a ∈ c] χ_a(s₀) √(π_a / π̄_c)`. With the read rule this gives
`Var(g | reads) ≤ η` on every transcript. -/

namespace Nightfall.GEv6.OneQuery
open Finset Nightfall.GEv6 Nightfall.StructuralInformation.T2UniformParseval

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

attribute [local instance] quotFintype

open Classical

/-! ### Transcripts and posterior secrets -/

/-- The posterior secret `s₀ · (t ∘ mk)`. -/
noncomputable def post (L : Submodule (ZMod 2) V) (s0 : AddChar V ℂ)
    (t : AddChar (V ⧸ L) ℂ) : AddChar V ℂ where
  toFun x := s0 x * t (Submodule.Quotient.mk x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro x y
    simp only [AddChar.map_add_eq_mul, Submodule.Quotient.mk_add]
    ring

theorem post_apply (L : Submodule (ZMod 2) V) (s0 : AddChar V ℂ) (t : AddChar (V ⧸ L) ℂ)
    (x : V) : post L s0 t x = s0 x * t (Submodule.Quotient.mk x) := rfl

theorem char_ne_zero (s : AddChar V ℂ) (x : V) : s x ≠ 0 := by
  rcases char_sign (fun y => binary_add_self_zero y) s x with h | h <;> rw [h] <;> norm_num

theorem char_mul_self (s : AddChar V ℂ) (x : V) : s x * s x = 1 := by
  rw [← AddChar.map_add_eq_mul, binary_add_self_zero, AddChar.map_zero_eq_one]

theorem sign_post (L : Submodule (ZMod 2) V) (s0 : AddChar V ℂ) (t : AddChar (V ⧸ L) ℂ)
    (x : V) : sign (post L s0 t) x = sign s0 x * sign t (Submodule.Quotient.mk x) := by
  unfold sign
  rw [post_apply]
  rcases char_sign (fun y => binary_add_self_zero y) s0 x with h | h <;>
  rcases char_sign (fun y => binary_add_self_zero y) t (Submodule.Quotient.mk x) with h' | h' <;>
  rw [h, h'] <;> simp

theorem post_agree (L : Submodule (ZMod 2) V) (s0 : AddChar V ℂ) (t : AddChar (V ⧸ L) ℂ)
    {x : V} (hx : x ∈ L) : post L s0 t x = s0 x := by
  rw [post_apply, (Submodule.Quotient.mk_eq_zero L).mpr hx, AddChar.map_zero_eq_one, mul_one]

theorem post_injective (L : Submodule (ZMod 2) V) (s0 : AddChar V ℂ) :
    Function.Injective (post L s0) := by
  intro t t' h
  ext c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L c
  have hx := DFunLike.congr_fun h x
  rw [post_apply, post_apply] at hx
  exact mul_left_cancel₀ (char_ne_zero s0 x) hx

theorem respects (L : Submodule (ZMod 2) V) (u : AddChar V ℂ) (hu : ∀ x ∈ L, u x = 1)
    {x y : V} (h : (Submodule.Quotient.mk x : V ⧸ L) = Submodule.Quotient.mk y) :
    u x = u y := by
  rw [Submodule.Quotient.eq] at h
  have e : x = y + (x - y) := by abel
  rw [e, AddChar.map_add_eq_mul, hu _ h, mul_one]

/-- A character trivial on `L`, read on `V ⧸ L`. -/
noncomputable def descendFun (L : Submodule (ZMod 2) V) (u : AddChar V ℂ) (c : V ⧸ L) : ℂ :=
  u (Function.surjInv (Submodule.Quotient.mk_surjective L) c)

theorem descendFun_mk (L : Submodule (ZMod 2) V) (u : AddChar V ℂ) (hu : ∀ x ∈ L, u x = 1)
    (x : V) : descendFun L u (Submodule.Quotient.mk x) = u x :=
  respects L u hu (Function.surjInv_eq (Submodule.Quotient.mk_surjective L) _)

noncomputable def descend (L : Submodule (ZMod 2) V) (u : AddChar V ℂ)
    (hu : ∀ x ∈ L, u x = 1) : AddChar (V ⧸ L) ℂ where
  toFun := descendFun L u
  map_zero_eq_one' := by
    rw [← Submodule.Quotient.mk_zero (p := L), descendFun_mk L u hu, AddChar.map_zero_eq_one]
  map_add_eq_mul' := by
    intro c d
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L c
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective L d
    rw [← Submodule.Quotient.mk_add, descendFun_mk L u hu, descendFun_mk L u hu,
      descendFun_mk L u hu, AddChar.map_add_eq_mul]

/-- Pointwise product of two characters. -/
noncomputable def mulC (s r : AddChar V ℂ) : AddChar V ℂ where
  toFun x := s x * r x
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro x y
    simp only [AddChar.map_add_eq_mul]
    ring

theorem post_surj (L : Submodule (ZMod 2) V) (s0 s : AddChar V ℂ)
    (hs : ∀ x ∈ L, s x = s0 x) : ∃ t, post L s0 t = s := by
  have hu : ∀ x ∈ L, mulC s s0 x = 1 := by
    intro x hx
    show s x * s0 x = 1
    rw [hs x hx, char_mul_self]
  refine ⟨descend L (mulC s s0) hu, ?_⟩
  ext x
  rw [post_apply]
  show s0 x * descendFun L (mulC s s0) (Submodule.Quotient.mk x) = s x
  rw [descendFun_mk L _ hu]
  show s0 x * (s x * s0 x) = s x
  calc s0 x * (s x * s0 x) = s x * (s0 x * s0 x) := by ring
    _ = s x := by rw [char_mul_self, mul_one]

/-- Secrets agreeing with `s₀`, a subspace. -/
def agreeSub (s s0 : AddChar V ℂ) : Submodule (ZMod 2) V where
  carrier := {x | s x = s0 x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hx, hy]
  smul_mem' := by
    intro c x hx
    have hc : c = 0 ∨ c = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) c
    rcases hc with rfl | rfl
    · simp
    · simpa using hx

/-- Agreeing on the read labels is agreeing on their span. -/
theorem transcript_iff (S : Finset V) (s s0 : AddChar V ℂ) :
    (∀ a ∈ S, s a = s0 a) ↔ ∀ x ∈ Submodule.span (ZMod 2) (S : Set V), s x = s0 x := by
  constructor
  · intro h x hx
    have hle : Submodule.span (ZMod 2) (S : Set V) ≤ agreeSub s s0 :=
      Submodule.span_le.mpr (fun a ha => h a (Finset.mem_coe.mp ha))
    exact hle hx
  · intro h a ha
    exact h a (Submodule.subset_span (Finset.mem_coe.mpr ha))

/-- **The posterior is the transcript class.** A secret is of the form `post (span S) s₀ t`
iff it gives the same reads as `s₀` on every label of `S`; `t` is then unique. -/
theorem posterior_eq_transcript_class (S : Finset V) (s0 s : AddChar V ℂ) :
    (∃ t, post (Submodule.span (ZMod 2) (S : Set V)) s0 t = s) ↔ ∀ a ∈ S, s a = s0 a := by
  constructor
  · rintro ⟨t, rfl⟩ a ha
    exact post_agree _ s0 t (Submodule.subset_span (Finset.mem_coe.mpr ha))
  · intro h
    exact post_surj _ s0 s ((transcript_iff S s s0).mp h)

/-! ### The transcript-twisted class contraction -/

/-- `M_{a,c} = [a ∈ c] σ_a √(π_a / π̄_c)`. -/
noncomputable def classMat (L : Submodule (ZMod 2) V) (w : V → ℝ) (σ : V → ℝ) (a : V)
    (c : V ⧸ L) : ℂ :=
  if (Submodule.Quotient.mk a : V ⧸ L) = c then ((σ a * Real.sqrt (w a / push L w c) : ℝ) : ℂ)
  else 0

theorem mass_le_push (L : Submodule (ZMod 2) V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (a : V) :
    w a ≤ push L w (Submodule.Quotient.mk a) := by
  unfold push sliceMass
  have h := Finset.single_le_sum
    (f := fun y : V => if (Submodule.Quotient.mk y : V ⧸ L) = Submodule.Quotient.mk a
      then w y else 0)
    (fun y _ => by
      split_ifs
      · exact hw y
      · exact le_rfl) (Finset.mem_univ a)
  rw [if_pos rfl] at h
  exact h

theorem sqrt_mass (P r : ℝ) (hr : 0 ≤ r) (hrP : r ≤ P) :
    Real.sqrt P * Real.sqrt (r / P) = Real.sqrt r := by
  rcases (hr.trans hrP).lt_or_eq with hP | hP
  · rw [← Real.sqrt_mul hP.le]
    congr 1
    field_simp
  · have hr0 : r = 0 := by linarith
    subst hr0
    simp

theorem sum_by_class (L : Submodule (ZMod 2) V) (f : V → ℝ) :
    ∑ a, f a = ∑ c : V ⧸ L, ∑ a, if (Submodule.Quotient.mk a : V ⧸ L) = c then f a else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem classMat_contraction (L : Submodule (ZMod 2) V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (σ : V → ℝ) (hσ : ∀ a, σ a * σ a = 1) (x : V ⧸ L → ℂ) :
    ∑ a, ‖mapVec (classMat L w σ) x a‖ ^ 2 ≤ ∑ c, ‖x c‖ ^ 2 := by
  have hmv : ∀ a, mapVec (classMat L w σ) x a =
      ((σ a * Real.sqrt (w a / push L w (Submodule.Quotient.mk a)) : ℝ) : ℂ) *
        x (Submodule.Quotient.mk a) := by
    intro a
    unfold mapVec classMat
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  have hn : ∀ a, ‖mapVec (classMat L w σ) x a‖ ^ 2 =
      w a / push L w (Submodule.Quotient.mk a) * ‖x (Submodule.Quotient.mk a)‖ ^ 2 := by
    intro a
    rw [hmv, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (div_nonneg (hw a) (push_nonneg L w hw _))]
    have h1 : σ a ^ 2 = 1 := by rw [sq]; exact hσ a
    rw [h1, one_mul]
  rw [Finset.sum_congr rfl (fun a _ => hn a), sum_by_class L]
  apply Finset.sum_le_sum
  intro c _
  have hterm : ∀ a, (if (Submodule.Quotient.mk a : V ⧸ L) = c then
      w a / push L w (Submodule.Quotient.mk a) * ‖x (Submodule.Quotient.mk a)‖ ^ 2 else 0) =
      (if (Submodule.Quotient.mk a : V ⧸ L) = c then w a else 0) *
        (‖x c‖ ^ 2 / push L w c) := by
    intro a
    split_ifs with h
    · rw [h]
      ring
    · simp
  have hp : (∑ a, if (Submodule.Quotient.mk a : V ⧸ L) = c then w a else 0) = push L w c := rfl
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_mul, hp]
  by_cases h0 : push L w c = 0
  · rw [h0, zero_mul]
    positivity
  · have e : push L w c * (‖x c‖ ^ 2 / push L w c) = ‖x c‖ ^ 2 := by field_simp
    rw [e]

/-! ### The conditional form -/

theorem term_real (a b : ℝ) (z : ℂ) : (star (a : ℂ) * z * (b : ℂ)).re = a * b * z.re := by
  have h : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
  rw [h]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

/-- The common summand of both sides of the conditional form. -/
noncomputable def termF (L : Submodule (ZMod 2) V) (w : V → ℝ) (K : V → V → ℂ)
    (s0 : AddChar V ℂ) (t : AddChar (V ⧸ L) ℂ) (i j : V) : ℝ :=
  sign s0 i * sign s0 j * (Real.sqrt (w i) * Real.sqrt (w j)) * (center K i j).re *
    sign t (Submodule.Quotient.mk i + Submodule.Quotient.mk j)

theorem term_eq (L : Submodule (ZMod 2) V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (K : V → V → ℂ) (s0 : AddChar V ℂ) (t : AddChar (V ⧸ L) ℂ) (i j : V) (c d : V ⧸ L) :
    Real.sqrt (push L w c * push L w d) *
        (star (classMat L w (sign s0) i c) * center K i j * classMat L w (sign s0) j d).re *
        sign t (c + d) =
      if (Submodule.Quotient.mk i : V ⧸ L) = c then
        (if (Submodule.Quotient.mk j : V ⧸ L) = d then termF L w K s0 t i j else 0) else 0 := by
  by_cases hi : (Submodule.Quotient.mk i : V ⧸ L) = c
  · by_cases hj : (Submodule.Quotient.mk j : V ⧸ L) = d
    · subst hi
      subst hj
      rw [if_pos rfl, if_pos rfl]
      unfold classMat
      rw [if_pos rfl, if_pos rfl, term_real, Real.sqrt_mul (push_nonneg L w hw _)]
      have e1 := sqrt_mass (push L w (Submodule.Quotient.mk i)) (w i) (hw i)
        (mass_le_push L w hw i)
      have e2 := sqrt_mass (push L w (Submodule.Quotient.mk j)) (w j) (hw j)
        (mass_le_push L w hw j)
      unfold termF
      rw [← e1, ← e2]
      ring
    · simp [classMat, hj]
  · simp [classMat, hi]

theorem collapse2 {κ : Type*} [Fintype κ] [DecidableEq κ] (a b : κ) (r : ℝ) :
    (∑ c, ∑ d, (if a = c then (if b = d then r else 0) else 0)) = r := by
  have h : ∀ c, (∑ d, (if a = c then (if b = d then r else 0) else 0)) =
      if a = c then r else 0 := by
    intro c
    split_ifs <;> simp
  simp only [h]
  simp

/-- **Conditional form (Section 4.1, paragraph after Lemma 4.1).** On the posterior of a
transcript, the centered acceptance is the one-query acceptance on `V ⧸ L` with weights
`π̄` and the compressed centered effect. -/
theorem conditional_form (L : Submodule (ZMod 2) V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (K : V → V → ℂ) (s0 : AddChar V ℂ) (t : AddChar (V ⧸ L) ℂ) :
    centeredAcceptance w (center K) (post L s0 t) =
      centeredAcceptance (push L w) (center (compress (classMat L w (sign s0)) K)) t := by
  have hL : centeredAcceptance w (center K) (post L s0 t) =
      ∑ i, ∑ j, termF L w K s0 t i j := by
    unfold centeredAcceptance
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Complex.re_ofReal_mul, Real.sqrt_mul (hw i), sign_post, Submodule.Quotient.mk_add,
      ← Nightfall.StructuralInformation.T2UniformParseval.sign_mul (fun y => binary_add_self_zero y) s0 i j]
    unfold termF
    ring
  have hR : centeredAcceptance (push L w) (center (compress (classMat L w (sign s0)) K)) t =
      ∑ i, ∑ j, termF L w K s0 t i j := by
    unfold centeredAcceptance
    have hterm : ∀ c d : V ⧸ L,
        ((Real.sqrt (push L w c * push L w d) : ℂ) *
          center (compress (classMat L w (sign s0)) K) c d).re * sign t (c + d) =
        ∑ i, ∑ j, (if (Submodule.Quotient.mk i : V ⧸ L) = c then
          (if (Submodule.Quotient.mk j : V ⧸ L) = d then termF L w K s0 t i j else 0)
            else 0) := by
      intro c d
      rw [center_compress, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum,
        Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      exact term_eq L w hw K s0 t i j c d
    simp only [hterm]
    rw [sum4_swap]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    exact collapse2 _ _ _
  rw [hL, hR]

/-- The acceptance probability is `½ ∑ π` plus its centered part. -/
theorem accept_center (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (K : V → V → ℂ) (s : AddChar V ℂ) :
    centeredAcceptance w K s = (1 / 2) * ∑ a, w a + centeredAcceptance w (center K) s := by
  unfold centeredAcceptance
  have hterm : ∀ a b, ((Real.sqrt (w a * w b) : ℂ) * K a b).re * sign s (a + b) =
      ((Real.sqrt (w a * w b) : ℂ) * center K a b).re * sign s (a + b) +
        (if a = b then (1 / 2) * w a else 0) := by
    intro a b
    unfold center
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, if_pos rfl, binary_add_self_zero]
      have hs : sign s 0 = 1 := by simp [sign]
      rw [hs, Real.sqrt_mul_self (hw a)]
      simp only [mul_sub, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      ring
    · rw [if_neg h, if_neg h, sub_zero, add_zero]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  ring

/-! ### Posterior variance and Theorem 4.2 -/

/-- The acceptance probability `g(s)` of the one-query algorithm. -/
noncomputable def acceptance (w : V → ℝ) (K : V → V → ℂ) (s : AddChar V ℂ) : ℝ :=
  centeredAcceptance w K s

/-- Posterior mean (the Bayes estimate `T`) given the transcript of `s₀` on `L`. -/
noncomputable def postMean (L : Submodule (ZMod 2) V) (f : AddChar V ℂ → ℝ)
    (s0 : AddChar V ℂ) : ℝ :=
  (∑ t : AddChar (V ⧸ L) ℂ, f (post L s0 t)) / (Fintype.card (V ⧸ L) : ℝ)

/-- Posterior variance given the transcript of `s₀` on `L`. -/
noncomputable def postVar (L : Submodule (ZMod 2) V) (f : AddChar V ℂ → ℝ)
    (s0 : AddChar V ℂ) : ℝ :=
  (∑ t : AddChar (V ⧸ L) ℂ, (f (post L s0 t) - postMean L f s0) ^ 2) /
    (Fintype.card (V ⧸ L) : ℝ)

theorem card_addChar_quot (L : Submodule (ZMod 2) V) :
    (∑ _t : AddChar (V ⧸ L) ℂ, (1 : ℝ)) = (Fintype.card (V ⧸ L) : ℝ) := by
  have h := polynomial_mean (fun y : V ⧸ L => binary_add_self_zero y)
    (fun z : V ⧸ L => if z = 0 then (1 : ℝ) else 0)
  have hp : ∀ t : AddChar (V ⧸ L) ℂ,
      polynomial univ (fun z : V ⧸ L => if z = 0 then (1 : ℝ) else 0) t = 1 := by
    intro t
    unfold polynomial
    simp [sign]
  simp only [hp, if_pos rfl] at h
  have hc : (Fintype.card (V ⧸ L) : ℝ) ≠ 0 := by positivity
  exact (div_eq_one_iff_eq hc).mp h

/-- **Every-transcript variance.** If the read span `L` satisfies the stopping condition,
then for every effect and every transcript the posterior variance of `g` is at most `η`. -/
theorem posterior_variance_le (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (η : ℝ) (hη : 0 < η) (L : Submodule (ZMod 2) V)
    (hstop : ∀ d : V ⧸ L, d ≠ 0 → overlap (push L w) translateEquiv d ≤ 4 * η)
    (K : V → V → ℂ) (hK : IsEffect K) (s0 : AddChar V ℂ) :
    postVar L (acceptance w K) s0 ≤ η := by
  set M := classMat L w (sign s0) with hM
  have hσ : ∀ a, sign s0 a * sign s0 a = 1 := by
    intro a
    rw [Nightfall.StructuralInformation.T2UniformParseval.sign_mul (fun y => binary_add_self_zero y), binary_add_self_zero]
    simp [sign]
  have hKc : IsEffect (compress M K) :=
    compress_isEffect hK (classMat_contraction L w hw (sign s0) hσ)
  set B : AddChar (V ⧸ L) ℂ → ℝ := fun t =>
    centeredAcceptance (push L w) (center (compress M K)) t with hB
  have hg : ∀ t, acceptance w K (post L s0 t) = 1 / 2 + B t := by
    intro t
    unfold acceptance
    rw [accept_center w hw, hw1, conditional_form L w hw K s0 t]
    ring
  have hN : (Fintype.card (V ⧸ L) : ℝ) ≠ 0 := by positivity
  have h12 : (∑ _t : AddChar (V ⧸ L) ℂ, (1 / 2 : ℝ)) = 1 / 2 * (Fintype.card (V ⧸ L) : ℝ) := by
    rw [← card_addChar_quot L, Finset.mul_sum, mul_one]
  have hmean : postMean L (acceptance w K) s0 =
      1 / 2 + (∑ t, B t) / (Fintype.card (V ⧸ L) : ℝ) := by
    unfold postMean
    simp only [hg]
    rw [Finset.sum_add_distrib, h12]
    field_simp
  have hvar : postVar L (acceptance w K) s0 =
      (∑ t : AddChar (V ⧸ L) ℂ,
        (B t - (∑ t', B t') / (Fintype.card (V ⧸ L) : ℝ)) ^ 2) /
        (Fintype.card (V ⧸ L) : ℝ) := by
    unfold postVar
    rw [hmean]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [hg]
    ring
  rw [hvar]
  exact read_rule_variance w hw hw1 η hη L hstop (center (compress M K))
    (center_norm_symm hKc) (center_row_energy hKc)

/-- **Theorem 4.2 (One-query simulation on linear sources).** For every query
distribution `π` (`w`, extended by zero to `V`) and every `η > 0` there is one
deterministic, nonadaptive set `S` of original supported labels, depending only on `π`,
with `|S| ≤ rank(supp π)` and `|S| ≤ H₂(π)/(2η)` (here `H(π)/(2η ln 2)`), such that for
every one-query algorithm with effect `0 ⪯ K ⪯ I` and every transcript, the posterior
variance of the acceptance probability given the reads of `S` is at most `η`. The posterior
of a transcript is exactly the set of secrets consistent with it
(`posterior_eq_transcript_class`). -/
theorem one_query_simulation (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset V, (∀ a ∈ S, 0 < w a) ∧
      S.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {a : V | 0 < w a}) ∧
      (S.card : ℝ) ≤ entropy w / (2 * η * Real.log 2) ∧
      ∀ K : V → V → ℂ, IsEffect K → ∀ s0 : AddChar V ℂ,
        postVar (Submodule.span (ZMod 2) (S : Set V)) (acceptance w K) s0 ≤ η := by
  obtain ⟨S, h1, h2, h3, hstop⟩ := one_query_read_rule w hw hw1 η hη
  exact ⟨S, h1, h2, h3, fun K hK s0 =>
    posterior_variance_le w hw hw1 η hη _ hstop K hK s0⟩

end Nightfall.GEv6.OneQuery
