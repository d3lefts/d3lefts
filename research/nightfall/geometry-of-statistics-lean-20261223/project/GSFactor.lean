import GSFactorStatements
import GSClassicalMain

/-! A bent function on the code gives a law that is far from uniform but locally close. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Characters
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem chr_zero_right (u : Word κ) : chr u 0 = 1 := by
  unfold chr
  simp [sgn_zero]

theorem chr_zero_left (x : Word κ) : chr 0 x = 1 := by
  rw [chr_comm, chr_zero_right]

theorem chr_sq (u x : Word κ) : chr u x ^ 2 = 1 := by
  rw [pow_two, chr_mul_self]

theorem card_word : Fintype.card (Word κ) = 2 ^ Fintype.card κ := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]

/-- The Fourier transform of `(-1)^(a·b)`. -/
theorem bent_sum (α β : Word κ) :
    ∑ a : Word κ, ∑ b : Word κ, chr a b * (chr α a * chr β b) =
      (2 : ℝ) ^ Fintype.card κ * chr α β := by
  have h1 : ∀ a : Word κ, ∑ b : Word κ, chr a b * (chr α a * chr β b) =
      if a = β then (2 : ℝ) ^ Fintype.card κ * chr α β else 0 := by
    intro a
    have h2 : ∀ b : Word κ, chr a b * (chr α a * chr β b) = chr α a * chr b (a + β) := by
      intro b
      rw [chr_comm b (a + β), chr_add_left]
      ring
    simp only [h2]
    rw [← Finset.mul_sum]
    split_ifs with h
    · subst h
      have h3 : a + a = 0 := by
        funext i
        exact z2_add_self _
      simp only [h3, chr_zero_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [card_word]
      push_cast
      ring
    · rw [sum_chr, mul_zero]
      intro h0
      apply h
      funext i
      exact z2_eq_of_add _ _ (congrFun h0 i)
  simp only [h1]
  rw [Finset.sum_ite_eq' Finset.univ β]
  simp

/-- A linear form is a dot product. -/
theorem form_rep (φ : Word κ →ₗ[ZMod 2] ZMod 2) :
    ∃ α : Word κ, ∀ a, φ a = ∑ i, α i * a i := by
  refine ⟨fun i => φ (fun j => if i = j then 1 else 0), fun a => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ φ a]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

end Characters

section Law
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_uniform (C : Code ι) (g : Word ι → ℝ) :
    ∑ x, uniformLaw C x * g x =
      ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹ * ∑ᶠ c : C, g (c : Word ι) := by
  classical
  haveI : Fintype C := Fintype.ofFinite C
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  have h1 : ∑ x, uniformLaw C x * g x = ∑ x ∈ Finset.univ.filter (fun x : Word ι => x ∈ C),
      ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹ * g x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ C
    · rw [if_pos hx, uniformLaw_mem hx]
    · rw [if_neg hx, uniformLaw_off hx, zero_mul]
  rw [h1]
  exact Finset.sum_subtype _ (fun x => by simp) _

/-- A sign function on the code all of whose Fourier coefficients have the same size. -/
theorem exists_bent {C : Code ι} (hC : Even (Module.finrank (ZMod 2) C)) :
    ∃ f : Word ι → ℝ, (∀ x, f x = 1 ∨ f x = -1) ∧
      ∀ u, (∑ x, uniformLaw C x * (f x * chr u x)) ^ 2 =
        ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹ := by
  classical
  obtain ⟨s, hs⟩ := hC
  have hdim : Module.finrank (ZMod 2) C =
      Module.finrank (ZMod 2) (Word (Fin s) × Word (Fin s)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, hs]
  let e : C ≃ₗ[ZMod 2] (Word (Fin s) × Word (Fin s)) := LinearEquiv.ofFinrankEq _ _ hdim
  let f : Word ι → ℝ := fun x =>
    if h : x ∈ C then chr (e ⟨x, h⟩).1 (e ⟨x, h⟩).2 else 1
  have hf : ∀ c : C, f c = chr (e c).1 (e c).2 := fun c => dif_pos c.2
  have hsgn : ∀ a : ZMod 2, sgn a = 1 ∨ sgn a = -1 := by
    intro a
    rcases z2_cases a with rfl | rfl
    · exact Or.inl sgn_zero
    · exact Or.inr sgn_one
  refine ⟨f, fun x => ?_, fun u => ?_⟩
  · by_cases h : x ∈ C
    · have h1 := hf ⟨x, h⟩
      have h2 : f x = chr (e ⟨x, h⟩).1 (e ⟨x, h⟩).2 := h1
      rw [h2]
      exact hsgn _
    · left
      exact dif_neg h
  haveI : Fintype C := Fintype.ofFinite C
  let φ : (Word (Fin s) × Word (Fin s)) →ₗ[ZMod 2] ZMod 2 :=
    (dotWith u) ∘ₗ C.subtype ∘ₗ e.symm.toLinearMap
  obtain ⟨α, hα⟩ := form_rep (φ ∘ₗ LinearMap.inl (ZMod 2) (Word (Fin s)) (Word (Fin s)))
  obtain ⟨β, hβ⟩ := form_rep (φ ∘ₗ LinearMap.inr (ZMod 2) (Word (Fin s)) (Word (Fin s)))
  have hchr : ∀ p : Word (Fin s) × Word (Fin s),
      chr u (e.symm p : Word ι) = chr α p.1 * chr β p.2 := by
    intro p
    have h1 : φ p = ∑ i, α i * p.1 i + ∑ i, β i * p.2 i := by
      rw [← hα, ← hβ]
      show φ p = φ (p.1, 0) + φ (0, p.2)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h2 : φ p = ∑ i, u i * (e.symm p : Word ι) i := dot_comm _ _
    unfold chr
    rw [← h2, h1, sgn_add]
  have hsum : ∑ x, uniformLaw C x * (f x * chr u x) =
      ((2 : ℝ) ^ (s + s))⁻¹ * ((2 : ℝ) ^ s * chr α β) := by
    rw [sum_uniform C (fun x => f x * chr u x), finsum_eq_sum_of_fintype, hs]
    congr 1
    rw [← Equiv.sum_comp e.symm.toEquiv, Fintype.sum_prod_type]
    have h := bent_sum α β
    rw [Fintype.card_fin] at h
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    show f (e.symm (a, b)) * chr u (e.symm (a, b) : Word ι) = _
    rw [hchr, hf, LinearEquiv.apply_symm_apply]
  rw [hsum, mul_pow, mul_pow, chr_sq, mul_one, hs, pow_add]
  have h2 : ((2 : ℝ) ^ s) ≠ 0 := by positivity
  field_simp

/-- A word on `A`, extended by zero. -/
def padWord (A : Finset ι) (w : Word A) : Word ι := fun i => if h : i ∈ A then w ⟨i, h⟩ else 0

theorem fourier_pad (A : Finset ι) (p : Word ι → ℝ) (w : Word A) :
    fourier (lawMarginal A p) w = fourier p (padWord A w) := by
  rw [fourier_eq_marginal p (A := A) (u := padWord A w) fun i hi => dif_neg hi]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold chr
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : padWord A w i = w i := dif_pos i.2
  rw [h]

theorem padWord_zero (A : Finset ι) : padWord A 0 = 0 := by
  funext i
  unfold padWord
  split_ifs <;> rfl

theorem fourier_sub (p q : Word ι → ℝ) (u : Word ι) :
    fourier (fun x => p x - q x) u = fourier p u - fourier q u := by
  unfold fourier
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Small coefficients give close marginals. -/
theorem tv_marginal_le {p q : Word ι → ℝ} {Q : ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (h : ∀ u, (fourier p u - fourier q u) ^ 2 ≤ Q) {A : Finset ι} {k : ℕ} (hA : A.card ≤ k) :
    (2 * tv (lawMarginal A p) (lawMarginal A q)) ^ 2 ≤ (2 ^ k - 1) * Q := by
  classical
  have hQ : 0 ≤ Q := (sq_nonneg _).trans (h 0)
  let m : Word A → ℝ := fun a => lawMarginal A p a - lawMarginal A q a
  have hF : ∀ w, fourier m w ^ 2 ≤ Q - if w = 0 then Q else 0 := by
    intro w
    have h1 : fourier m w = fourier p (padWord A w) - fourier q (padWord A w) := by
      rw [← fourier_pad, ← fourier_pad]
      exact fourier_sub _ _ w
    split_ifs with hw
    · have h2 : ∀ g : Word ι → ℝ, fourier g 0 = ∑ x, g x := fun g => by
        unfold fourier
        exact Finset.sum_congr rfl fun x _ => by rw [chr_zero_left, mul_one]
      rw [h1, hw, padWord_zero, h2, h2, hp.2, hq.2]
      norm_num
    · rw [h1, sub_zero]
      exact h _
  have hcard : (Fintype.card (Word A) : ℝ) = 2 ^ A.card := by
    rw [card_word, Fintype.card_coe]
    push_cast
    rfl
  have h1 : (Fintype.card (Word A) : ℝ) * ∑ a, m a ^ 2 ≤ (2 ^ A.card - 1) * Q := by
    rw [← parseval]
    refine (Finset.sum_le_sum fun w _ => hF w).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
      Finset.sum_ite_eq' Finset.univ (0 : Word A), if_pos (Finset.mem_univ _)]
    ring
  have h2 : (∑ a, |m a|) ^ 2 ≤ (Fintype.card (Word A) : ℝ) * ∑ a, m a ^ 2 := by
    refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
    simp only [sq_abs, Finset.card_univ]
  have h3 : 2 * tv (lawMarginal A p) (lawMarginal A q) = ∑ a, |m a| := by
    unfold tv
    ring
  rw [h3]
  refine h2.trans (h1.trans (mul_le_mul_of_nonneg_right ?_ hQ))
  have h4 : (2 : ℝ) ^ A.card ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hA
  linarith

theorem lawLocalDist_nonneg (k : ℕ) (p q : Word ι → ℝ) : 0 ≤ lawLocalDist k p q := by
  refine Real.sSup_nonneg ?_
  rintro t ⟨A, _, rfl⟩
  unfold tv
  positivity

theorem lawLocalDist_le {k : ℕ} {p q : Word ι → ℝ} {T : ℝ}
    (h : ∀ A : Finset ι, A.card ≤ k → tv (lawMarginal A p) (lawMarginal A q) ≤ T) :
    lawLocalDist k p q ≤ T := by
  refine csSup_le ⟨_, ∅, by simp, rfl⟩ ?_
  rintro t ⟨A, hA, rfl⟩
  exact h A hA

/-- The law built from a bent function. -/
theorem exists_far_law {C : Code ι} (hC : Even (Module.finrank (ZMod 2) C)) :
    ∃ p : Word ι → ℝ, IsLaw p ∧ (∀ x, x ∉ C → p x = 0) ∧
      tv p (uniformLaw C) = (1 - ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹) / 4 ∧
      ∀ k, lawLocalDist k p (uniformLaw C) ≤
        Real.sqrt (2 ^ k - 1) / (4 * Real.sqrt (2 ^ Module.finrank (ZMod 2) C)) := by
  obtain ⟨f, hf, hbent⟩ := exists_bent hC
  set N : ℝ := 2 ^ Module.finrank (ZMod 2) C with hN
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hN0 : 0 < N := by linarith
  have hU := isLaw_uniform C
  set μ : ℝ := ∑ x, uniformLaw C x * f x with hμ
  have hμ2 : μ ^ 2 = N⁻¹ := by
    have h := hbent 0
    simp only [chr_zero_left, mul_one] at h
    exact h
  have hμ1 : μ ^ 2 ≤ 1 := by
    rw [hμ2]
    exact inv_le_one_of_one_le₀ hN1
  have hμb : |μ| ≤ 1 := by
    rw [← sq_abs] at hμ1
    nlinarith [abs_nonneg μ]
  obtain ⟨hμl, hμu⟩ := abs_le.mp hμb
  let p : Word ι → ℝ := fun x => uniformLaw C x * (1 + (f x - μ) / 2)
  have hp : IsLaw p := by
    constructor
    · intro x
      refine mul_nonneg (hU.1 x) ?_
      rcases hf x with h | h <;> rw [h] <;> linarith
    · have h1 : ∀ x, p x = uniformLaw C x * (1 - μ / 2) + uniformLaw C x * f x / 2 :=
        fun x => by simp only [p]; ring
      simp only [h1]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hU.2, ← hμ]
      ring
  have hoff : ∀ x, x ∉ C → p x = 0 := fun x hx => by
    simp only [p, uniformLaw_off hx, zero_mul]
  have htv : tv p (uniformLaw C) = (1 - N⁻¹) / 4 := by
    have h1 : ∀ x, |p x - uniformLaw C x| =
        uniformLaw C x / 2 - uniformLaw C x * f x * (μ / 2) := by
      intro x
      have e : p x - uniformLaw C x = uniformLaw C x * ((f x - μ) / 2) := by
        simp only [p]
        ring
      rw [e, abs_mul, abs_of_nonneg (hU.1 x)]
      rcases hf x with h | h
      · rw [h, abs_of_nonneg (by linarith)]
        ring
      · rw [h, abs_of_nonpos (by linarith)]
        ring
    unfold tv
    simp only [h1]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, hU.2, ← hμ, ← hμ2]
    ring
  have hcoef : ∀ u, (fourier p u - fourier (uniformLaw C) u) ^ 2 ≤ N⁻¹ / 4 := by
    intro u
    by_cases hu : u ∈ dualCode C
    · rw [fourier_dual hoff hu, hp.2, fourier_uniform_dual hu, sub_self, zero_pow two_ne_zero]
      positivity
    · have h0 := fourier_uniform_off hu
      have h1 : fourier p u = (∑ x, uniformLaw C x * (f x * chr u x)) / 2 +
          (1 - μ / 2) * fourier (uniformLaw C) u := by
        unfold fourier
        rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by simp only [p]; ring
      rw [h1, h0, mul_zero, add_zero, sub_zero, div_pow, hbent u]
      norm_num
  refine ⟨p, hp, hoff, htv, fun k => lawLocalDist_le fun A hA => ?_⟩
  have h1 := tv_marginal_le hp hU hcoef hA
  have hk : (0 : ℝ) ≤ 2 ^ k - 1 := by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [div_pow, mul_pow, Real.sq_sqrt hk, Real.sq_sqrt hN0.le, le_div_iff₀ (by positivity)]
  have h2 : (2 ^ k - 1) * (N⁻¹ / 4) * (4 * N) = (2 : ℝ) ^ k - 1 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 4 * N)]

theorem factor_needed {C : Code ι} (h0 : C ≠ ⊥) (hC : Even (Module.finrank (ZMod 2) C))
    {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : StabilityConstant C k c) :
    (1 - ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹) *
      Real.sqrt (2 ^ Module.finrank (ZMod 2) C) / Real.sqrt (2 ^ k - 1) ≤ c := by
  obtain ⟨p, hp, _, htv, hT⟩ := exists_far_law hC
  have h1 := hc p hp
  have hTk := hT k
  have hT0 := lawLocalDist_nonneg k p (uniformLaw C)
  rw [htv] at h1
  have hr : Module.finrank (ZMod 2) C ≠ 0 := fun h => h0 (Submodule.finrank_eq_zero.mp h)
  set N : ℝ := 2 ^ Module.finrank (ZMod 2) C with hN
  have hN1 : 1 < N := one_lt_pow₀ (by norm_num) hr
  have hinv : N⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN1
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  have hk1 : (1 : ℝ) < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  have hq : 0 < Real.sqrt (2 ^ k - 1) := Real.sqrt_pos.mpr (by linarith)
  have hc0 : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hneg.le (neg_nonpos.mpr hT0)]
  have h2 : (1 - N⁻¹) / 4 ≤ c * (Real.sqrt (2 ^ k - 1) / (4 * Real.sqrt N)) :=
    h1.trans (mul_le_mul_of_nonneg_left hTk hc0)
  rw [div_le_iff₀ hq]
  have h3 : c * (Real.sqrt (2 ^ k - 1) / (4 * Real.sqrt N)) * (4 * Real.sqrt N) =
      c * Real.sqrt (2 ^ k - 1) := by
    field_simp
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 4 * Real.sqrt N)
  rw [h3] at h4
  linarith

end Law

theorem factorLaw : claimFactorLaw := by
  intro ι _ _ C hC k
  obtain ⟨p, hp, hoff, htv, hT⟩ := exists_far_law hC
  refine ⟨p, hp, hoff, htv, ?_⟩
  have h1 := hT k
  rw [htv]
  set N : ℝ := 2 ^ Module.finrank (ZMod 2) C with hN
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  have hinv : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  rw [le_div_iff₀ (by positivity)] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hinv)]

theorem factorNeeded : claimFactorNeeded := by
  intro ι _ _ C h0 hC k hk c hc
  exact factor_needed h0 hC hk hc

end Nightfall.GeometryOfStatistics
