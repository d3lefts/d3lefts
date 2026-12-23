import Nightfall.Deficit
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Theorem 2.8 (frozen edition): intermediate-deficit order

For a hypersurface `A = {g = 0}` with `g` irreducible and `I(A) = (g)`:

* `restricted_le_pow_span` : `J_r ⊆ (g)^r` for every `r`;
* `pow_mem_restricted_of_disjoint` and `restricted_eq_pow_span_of_disjoint` :
  if `r ≥ 1` disjoint `p`-element node sets exist, then `J_r = (g)^r`;
* `exists_disjoint_nodes` : such node sets exist when `P ≥ r p`.

The base field is any field of characteristic zero (in the paper, `ℝ`).
The proof follows the paper: an element of `I(Z_r)` vanishes on every
coordinate flat `Φ(a) + span{e_i : i ∈ S}`, `|S| ≤ r - 1`, `a ∈ A`; hence all
Taylor coefficients of order below `r` of `h = F ∘ Φ` along a coordinate
direction lie in `(g)`, and the Leibniz computation modulo the prime `(g)`
forces `g^r ∣ h`.
-/

open scoped BigOperators
open MvPolynomial

namespace Nightfall.Recoverability

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-! ## Directional Taylor expansion -/

section Shift
variable {p : ℕ}

/-- `P(a) ↦ P(a + ε e_i)`, as a polynomial in `ε` over `K[a]`. -/
noncomputable def shiftDir (i : Fin p) :
    MvPolynomial (Fin p) K →ₐ[K] Polynomial (MvPolynomial (Fin p) K) :=
  MvPolynomial.aeval
    (fun j => Polynomial.C (X j) + if j = i then Polynomial.X else 0)

theorem coeff_one_mul {R : Type*} [CommSemiring R] (A B : Polynomial R) :
    (A * B).coeff 1 = A.coeff 0 * B.coeff 1 + A.coeff 1 * B.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [add_comm]

theorem shiftDir_coeff (i : Fin p) (P : MvPolynomial (Fin p) K) :
    (shiftDir i P).coeff 0 = P ∧ (shiftDir i P).coeff 1 = pderiv i P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [shiftDir, Polynomial.coeff_C]
  | add P Q hP hQ =>
    simp [map_add, Polynomial.coeff_add, hP.1, hP.2, hQ.1, hQ.2]
  | mul_X P j hP =>
    rw [map_mul, coeff_one_mul, Polynomial.mul_coeff_zero, hP.1, hP.2]
    refine ⟨?_, ?_⟩
    · by_cases h : j = i <;> simp [shiftDir, h]
    · rw [Derivation.leibniz, pderiv_X]
      by_cases h : j = i
      · subst h; simp [shiftDir, mul_comm]
      · simp [shiftDir, h, Pi.single_apply, mul_comm]

/-- Evaluating the directional expansion at `a` and `ε`. -/
theorem eval_map_shiftDir (i : Fin p) (P : MvPolynomial (Fin p) K)
    (a : Fin p → K) (ε : K) :
    Polynomial.eval ε ((shiftDir i P).map (MvPolynomial.eval a)) =
      MvPolynomial.eval (fun j => a j + if j = i then ε else 0) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftDir]
  | add P Q hP hQ => simp [map_add, Polynomial.map_add, hP, hQ]
  | mul_X P j hP =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hP]
    by_cases h : j = i <;> simp [shiftDir, h]

end Shift

/-! ## Killing coordinates outside a set -/

section Kill
variable {σ : Type*} [DecidableEq σ]

theorem coeff_aeval_kill (S : Finset σ) (G : MvPolynomial σ K) (β : σ →₀ ℕ)
    (hβ : β.support ⊆ S) :
    (MvPolynomial.aeval (fun k => if k ∈ S then (X k : MvPolynomial σ K) else 0) G).coeff β =
      G.coeff β := by
  classical
  have hmono : ∀ (β' : σ →₀ ℕ) (c : K),
      MvPolynomial.aeval (fun k => if k ∈ S then (X k : MvPolynomial σ K) else 0)
        (monomial β' c) = if β'.support ⊆ S then monomial β' c else 0 := by
    intro β' c
    rw [aeval_monomial]
    split_ifs with h
    · rw [monomial_eq]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      simp [h hk]
    · obtain ⟨k, hk, hkS⟩ := Finset.not_subset.mp h
      have : (β'.prod fun n e =>
          (if n ∈ S then (X n : MvPolynomial σ K) else 0) ^ e) = 0 := by
        apply Finset.prod_eq_zero hk
        show (if k ∈ S then (X k : MvPolynomial σ K) else 0) ^ β' k = 0
        rw [if_neg hkS]
        exact zero_pow (Finsupp.mem_support_iff.mp hk)
      rw [this, mul_zero]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [hmono]
  by_cases hG : β ∈ G.support
  · rw [Finset.sum_eq_single β]
    · simp [hβ]
    · intro β' _ hne
      split_ifs <;> simp [coeff_monomial, hne]
    · intro h; exact absurd hG h
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hG).symm
    · intro β' hβ'
      have hne : β' ≠ β := fun e => hG (e ▸ hβ')
      split_ifs <;> simp [coeff_monomial, hne]

theorem card_support_le_degree (β : σ →₀ ℕ) :
    β.support.card ≤ β.sum (fun _ e => e) := by
  rw [Finsupp.sum, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro k hk
  exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)

end Kill

theorem eval_aeval_mv {σ τ : Type*} (g : σ → MvPolynomial τ K) (F : MvPolynomial σ K)
    (y : τ → K) :
    MvPolynomial.eval y (MvPolynomial.aeval g F) =
      MvPolynomial.eval (fun k => MvPolynomial.eval y (g k)) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

variable [CharZero K]

/-! ## Low Taylor coefficients of `F` at points of `Φ(A)` -/

theorem coeff_shift_eq_zero {p : ℕ} (t : I → K) (A : Set (Fin p → K)) (r : ℕ)
    {F : MvPolynomial I K} (hF : F ∈ vanishingIdeal (cappedNeighborhood t A (r - 1)))
    {a : Fin p → K} (ha : a ∈ A) (β : I →₀ ℕ) (hβ : β.sum (fun _ e => e) < r) :
    (MvPolynomial.aeval (fun k => C (evaluateCode t a k) + X k) F).coeff β = 0 := by
  classical
  set G := MvPolynomial.aeval (fun k => C (evaluateCode t a k) + X k) F with hGdef
  set S := β.support
  have hS : S.card ≤ r - 1 := by
    have := card_support_le_degree β
    show β.support.card ≤ r - 1
    omega
  have hzero : MvPolynomial.aeval (fun k => if k ∈ S then (X k : MvPolynomial I K) else 0) G = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_zero, eval_aeval_mv, hGdef, eval_aeval_mv]
    have hpt : (fun k => MvPolynomial.eval
        (fun k => MvPolynomial.eval y (if k ∈ S then (X k : MvPolynomial I K) else 0))
          (C (evaluateCode t a k) + X k)) =
        fun k => evaluateCode t a k + if k ∈ S then y k else 0 := by
      funext k
      by_cases hk : k ∈ S <;> simp [hk]
    rw [hpt]
    rw [mem_vanishingIdeal] at hF
    apply hF
    refine ⟨⟨S, hS⟩, a, ha, fun k hk => ?_⟩
    have hk' : k ∉ S := hk
    simp [hk']
  have := coeff_aeval_kill S G β (subset_refl _)
  rw [hzero] at this
  simpa using this.symm

/-- Along the line `a + ε e_i`, `F ∘ Φ` has no Taylor coefficient of order
below `r`, for `a ∈ A` and `F ∈ I(Z_r)`. -/
theorem X_pow_dvd_line {p : ℕ} (t : I → K) (A : Set (Fin p → K)) (r : ℕ)
    {F : MvPolynomial I K} (hF : F ∈ vanishingIdeal (cappedNeighborhood t A (r - 1)))
    {a : Fin p → K} (ha : a ∈ A) (w : I → K) :
    (Polynomial.X : Polynomial K) ^ r ∣
      MvPolynomial.aeval (fun k => Polynomial.C (evaluateCode t a k) +
        Polynomial.C (w k) * Polynomial.X) F := by
  classical
  set G := MvPolynomial.aeval (fun k => C (evaluateCode t a k) + X k) F with hGdef
  have hcomp : MvPolynomial.aeval (fun k => Polynomial.C (evaluateCode t a k) +
        Polynomial.C (w k) * Polynomial.X) F =
      MvPolynomial.aeval (fun k => Polynomial.C (w k) * Polynomial.X) G := by
    rw [hGdef, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have e : (fun k => Polynomial.C (evaluateCode t a k) + Polynomial.C (w k) * Polynomial.X) =
        (fun i => (MvPolynomial.aeval fun k => Polynomial.C (w k) * Polynomial.X)
          (C (evaluateCode t a i) + X i)) := by
      funext k
      simp [Polynomial.algebraMap_apply]
    rw [e]
  rw [hcomp, G.as_sum, map_sum]
  apply Finset.dvd_sum
  intro β hβ
  have hdeg : r ≤ β.sum (fun _ e => e) := by
    by_contra hlt
    exact (mem_support_iff.mp hβ) (coeff_shift_eq_zero t A r hF ha β (by omega))
  rw [aeval_monomial]
  have hprod : (β.prod fun k e => (Polynomial.C (w k) * Polynomial.X) ^ e) =
      (β.prod fun k e => Polynomial.C (w k) ^ e) *
        Polynomial.X ^ (β.sum fun _ e => e) := by
    simp_rw [mul_pow]
    rw [Finsupp.prod_mul]
    congr 1
    simp only [Finsupp.prod, Finsupp.sum]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  rw [hprod]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow _ hdeg) _) _

theorem eval_aeval_poly {σ : Type*} (g : σ → Polynomial K) (F : MvPolynomial σ K) (ε : K) :
    Polynomial.eval ε (MvPolynomial.aeval g F) =
      MvPolynomial.eval (fun k => Polynomial.eval ε (g k)) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

/-- All directional Taylor coefficients of order below `r` of an element of
`J_r` lie in `I(A)`. -/
theorem shift_coeff_mem {p : ℕ} (t : I → K) (A : Set (Fin p → K)) (r : ℕ)
    {F : MvPolynomial I K} (hF : F ∈ vanishingIdeal (cappedNeighborhood t A (r - 1)))
    (i : Fin p) (j : ℕ) (hj : j < r) :
    (shiftDir i (codePullback p t F)).coeff j ∈ vanishingIdeal A := by
  classical
  rw [mem_vanishingIdeal]
  intro a ha
  have hline : (shiftDir i (codePullback p t F)).map (MvPolynomial.eval a) =
      MvPolynomial.aeval (fun k => Polynomial.C (evaluateCode t a k) +
        Polynomial.C (t k ^ (i : ℕ)) * Polynomial.X) F := by
    apply Polynomial.funext
    intro ε
    rw [eval_map_shiftDir, eval_codePullback, eval_aeval_poly]
    have e : (evaluateCode t fun j => a j + if j = i then ε else 0) =
        (fun k => Polynomial.eval ε (Polynomial.C (evaluateCode t a k) +
          Polynomial.C (t k ^ (i : ℕ)) * Polynomial.X)) := by
      funext k
      simp only [evaluateCode, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    rw [e]
  have hdvd := X_pow_dvd_line t A r hF ha (fun k => t k ^ (i : ℕ))
  rw [← hline, Polynomial.X_pow_dvd_iff] at hdvd
  have := hdvd j hj
  rwa [Polynomial.coeff_map] at this

/-! ## The prime-ideal computation -/

/-- A nonconstant polynomial in characteristic zero has a coordinate derivative
outside the ideal it generates. -/
theorem exists_pderiv_not_dvd {p : ℕ} {g : MvPolynomial (Fin p) K} (hg : Irreducible g) :
    ∃ i, ¬ g ∣ pderiv i g := by
  classical
  have hg0 : g ≠ 0 := hg.ne_zero
  -- g is not constant
  have hdeg : g.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have hc : g.coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at h0; exact hg0 h0
    exact hg.not_isUnit (h0 ▸ ((Ne.isUnit hc).map C))
  obtain ⟨β, hβ, hβdeg⟩ := Finset.exists_mem_eq_sup g.support
    (Finset.nonempty_iff_ne_empty.mpr fun h => hg0 (MvPolynomial.support_eq_empty.mp h))
    (fun s => s.sum fun _ e => e)
  have hβ0 : β ≠ 0 := by
    intro h
    apply hdeg
    rw [totalDegree, hβdeg, h]
    simp
  obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hβ0 (Finsupp.ext h)
  refine ⟨i, fun hdvd => ?_⟩
  have hle : Finsupp.single i 1 ≤ β := by
    rw [Finsupp.single_le_iff]; omega
  have hpd : pderiv i g ≠ 0 := by
    intro h0
    have := coeff_pderiv (i := i) g (β - Finsupp.single i 1)
    rw [h0, tsub_add_cancel_of_le hle] at this
    simp only [MvPolynomial.coeff_zero, Pi.zero_apply] at this
    have hβi : (((β - Finsupp.single i 1 : Fin p →₀ ℕ) i : ℕ) : K) + 1 = ((β i : ℕ) : K) := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      push_cast [Nat.one_le_iff_ne_zero.mpr hi]
      ring
    rw [hβi] at this
    exact mul_ne_zero (mem_support_iff.mp hβ) (Nat.cast_ne_zero.mpr hi) this.symm
  -- degree drops under differentiation
  have hlt : (pderiv i g).totalDegree < g.totalDegree := by
    have hpos : 0 < g.totalDegree := Nat.pos_of_ne_zero hdeg
    have : (pderiv i g).totalDegree ≤ g.totalDegree - 1 := by
      apply Finset.sup_le
      intro m hm
      have hc := coeff_pderiv (i := i) g m
      have hm' : g.coeff (m + Finsupp.single i 1) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hc; exact (mem_support_iff.mp hm) hc
      have := le_totalDegree (mem_support_iff.mpr hm')
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl] at this
      omega
    omega
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact hpd hc
  have := totalDegree_mul_of_isDomain hg0 hc0
  rw [← hc] at this
  omega

/-- If `h = g^q u`, `g ∤ u`, `g ∤ ∂_i g`, and all directional coefficients of `h`
of order below `r` lie in the prime ideal `(g)`, then `r ≤ q`. -/
theorem le_of_shift_coeff_mem {p : ℕ} {g : MvPolynomial (Fin p) K} (hg : Irreducible g)
    {i : Fin p} (hi : ¬ g ∣ pderiv i g) {q r : ℕ} {u : MvPolynomial (Fin p) K}
    (hu : ¬ g ∣ u)
    (hcoeff : ∀ j < r, (shiftDir i (g ^ q * u)).coeff j ∈ Ideal.span {g}) : r ≤ q := by
  classical
  haveI : (Ideal.span ({g} : Set (MvPolynomial (Fin p) K))).IsPrime :=
    (Ideal.span_singleton_prime hg.ne_zero).mpr hg.prime
  set π := Ideal.Quotient.mk (Ideal.span ({g} : Set (MvPolynomial (Fin p) K)))
  have memπ : ∀ x, π x = 0 ↔ g ∣ x := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  set Gg := (shiftDir i g).map π
  set Uu := (shiftDir i u).map π
  have hH : (shiftDir i (g ^ q * u)).map π = Gg ^ q * Uu := by
    simp [Gg, Uu, map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow]
  have hdvd : (Polynomial.X) ^ r ∣ Gg ^ q * Uu := by
    rw [← hH, Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_map, memπ, ← Ideal.mem_span_singleton]
    exact hcoeff d hd
  have hG0 : Gg.coeff 0 = 0 := by
    rw [Polynomial.coeff_map, (shiftDir_coeff i g).1, memπ]
  have hGsplit : Gg = Polynomial.X * Gg.divX := by
    have := Polynomial.X_mul_divX_add Gg
    rw [hG0, map_zero, add_zero] at this
    exact this.symm
  have hD0 : Gg.divX.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_divX, Polynomial.coeff_map, (shiftDir_coeff i g).2]
    rw [Ne, memπ]; exact hi
  have hU0 : Uu.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map, (shiftDir_coeff i u).1, Ne, memπ]; exact hu
  set W := Gg.divX ^ q * Uu
  have hW0 : W.coeff 0 ≠ 0 := by
    simp only [W, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
      Polynomial.eval_pow] at hD0 hU0 ⊢
    exact mul_ne_zero (pow_ne_zero _ hD0) hU0
  have hfac : Gg ^ q * Uu = Polynomial.X ^ q * W := by
    nth_rewrite 1 [hGsplit]; ring
  by_contra hlt
  push_neg at hlt
  have h1 : (Polynomial.X) ^ q * Polynomial.X ∣ Polynomial.X ^ q * W := by
    rw [← pow_succ, ← hfac]
    exact (pow_dvd_pow _ hlt).trans hdvd
  have h2 : (Polynomial.X : Polynomial _) ∣ W :=
    (mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)).mp h1
  exact hW0 (Polynomial.X_dvd_iff.mp h2)

/-- **Theorem 2.8, first inclusion.** `J_r ⊆ (g)^r`. -/
theorem restricted_le_pow_span {p : ℕ} (t : I → K) (A : Set (Fin p → K))
    {g : MvPolynomial (Fin p) K} (hg : Irreducible g)
    (hA : vanishingIdeal A = Ideal.span {g}) (r : ℕ) :
    restrictedIdeal p t A r ≤ Ideal.span {g} ^ r := by
  classical
  unfold restrictedIdeal
  rw [Ideal.map_le_iff_le_comap]
  intro F hF
  rw [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  set h := codePullback p t F
  by_cases h0 : h = 0
  · rw [h0]; exact dvd_zero _
  obtain ⟨q, u, hu, hfac⟩ := WfDvdMonoid.max_power_factor h0 hg
  obtain ⟨i, hi⟩ := exists_pderiv_not_dvd hg
  have hrq : r ≤ q := by
    apply le_of_shift_coeff_mem hg hi hu
    intro j hj
    rw [← hfac, ← hA]
    exact shift_coeff_mem t A r hF i j hj
  rw [hfac]
  exact Dvd.dvd.mul_right (pow_dvd_pow g hrq) u

/-- The product of the interpolated pullbacks of `g` over `r` disjoint node
sets lies in `I(Z_r)` and restricts to `g^r` on the code. -/
theorem pow_mem_restricted_of_disjoint {p r : ℕ} [Infinite K] (t : I → K)
    (ht : Function.Injective t) (A : Set (Fin p → K)) {g : MvPolynomial (Fin p) K}
    (hgA : g ∈ vanishingIdeal A) (hr : 1 ≤ r) (J : Fin r → Finset I)
    (hJc : ∀ l, (J l).card = p) (hJd : Pairwise (Function.onFun Disjoint J)) :
    g ^ r ∈ restrictedIdeal p t A r := by
  classical
  set Y := ∏ l : Fin r, interpPullback p (J l) t g
  have hY : codePullback p t Y = g ^ r := by
    simp [Y, map_prod, codePullback_interpPullback _ t ht (hJc _)]
  rw [← hY]
  apply Ideal.mem_map_of_mem
  rw [mem_vanishingIdeal]
  rintro z ⟨⟨S, hS⟩, hz⟩
  -- some node set misses S
  obtain ⟨l, hl⟩ : ∃ l, Disjoint (J l) S := by
    by_contra hall
    push_neg at hall
    have hpick : ∀ l, ∃ k, k ∈ J l ∧ k ∈ S := fun l =>
      Finset.not_disjoint_iff.mp (hall l)
    choose f hfJ hfS using hpick
    have hinj : Function.Injective f := by
      intro l l' e
      by_contra hne
      exact Finset.disjoint_left.mp (hJd hne) (hfJ l) (e ▸ hfJ l')
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin r))) (t := S) f
      (fun l _ => hfS l) hinj.injOn
    simp at this
    omega
  have hfac := interpPullback_mem_cylinder A t ht S (J l) (hJc l) hl hgA
  rw [mem_vanishingIdeal] at hfac
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ l) (hfac z hz)

/-- **Theorem 2.8, equality.** With `r ≥ 1` disjoint `p`-element node sets,
`J_r = (g)^r`. -/
theorem restricted_eq_pow_span_of_disjoint {p r : ℕ} [Infinite K] (t : I → K)
    (ht : Function.Injective t) (A : Set (Fin p → K)) {g : MvPolynomial (Fin p) K}
    (hg : Irreducible g) (hA : vanishingIdeal A = Ideal.span {g}) (hr : 1 ≤ r)
    (J : Fin r → Finset I) (hJc : ∀ l, (J l).card = p)
    (hJd : Pairwise (Function.onFun Disjoint J)) :
    restrictedIdeal p t A r = Ideal.span {g} ^ r := by
  apply le_antisymm (restricted_le_pow_span t A hg hA r)
  rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
  exact pow_mem_restricted_of_disjoint t ht A
    (hA ▸ Ideal.mem_span_singleton_self g) hr J hJc hJd

/-- `P ≥ r p` supplies `r` pairwise disjoint `p`-element node sets. -/
theorem exists_disjoint_nodes {p r : ℕ} (h : r * p ≤ Fintype.card I) :
    ∃ J : Fin r → Finset I, (∀ l, (J l).card = p) ∧
      Pairwise (Function.onFun Disjoint J) := by
  classical
  set n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  have hlt : ∀ l : Fin r, ∀ k ∈ Finset.Ico (l.val * p) (l.val * p + p), k < n := by
    intro l k hk
    have hk' := (Finset.mem_Ico.mp hk).2
    have : l.val * p + p ≤ r * p := by
      have := l.isLt
      nlinarith
    omega
  refine ⟨fun l => ((Finset.Ico (l.val * p) (l.val * p + p)).attachFin (hlt l)).map
    e.toEmbedding, ?_, ?_⟩
  · intro l
    simp [Finset.card_attachFin]
  · intro l l' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_attachFin, Finset.mem_Ico,
      Equiv.toEmbedding_apply] at hx hx'
    obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hx
    obtain ⟨k', ⟨hk1', hk2'⟩, e'⟩ := hx'
    have hkk : k' = k := e.injective e'
    subst hkk
    apply hne
    apply Fin.ext
    rcases lt_trichotomy l.val l'.val with hl | hl | hl
    · have : l.val * p + p ≤ l'.val * p := by nlinarith
      omega
    · exact hl
    · have : l'.val * p + p ≤ l.val * p := by nlinarith
      omega

end Nightfall.Recoverability
