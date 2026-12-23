import Nightfall.CompSat
import Nightfall.Multiplicity

/-!
# The Calculus of Structure: Lemma 12.2, `J ⊆ S` for linear codes, and Theorem 12.3

`S_r(A) = diffPow A r` is the ideal of polynomials vanishing to order `r` at every point
of `A` (all Taylor coefficients of order below `r` vanish). Over a field of characteristic
zero, Zariski–Nagata identifies these with the symbolic powers `I(A)^(r)` for the radical
ideal `I(A)`; that identification is cited, not formalized, and the theorems below are
stated for `diffPow`.

* `diffPow_one` : `S_1(A) = I(A)`.
* `diffPow_strict` (Lemma 12.2) : char 0, `A ≠ ∅`, `I(A) ≠ 0` ⇒ `S_ℓ ⊋ S_{ℓ+1}` for every `ℓ`.
* `obstruction_le_diffPow` (the `J ⊆ S` input, SEP Theorem A in differential form) :
  for an affine-linear code, `J_r(A) ⊆ S_r(A)`, over any field of characteristic zero.
* `saturation_iff` (Theorem 12.3) : for block products of affine codes,
  `Σ_{i+j=r} S_i(A) S_j(B) = J_r(A × B)` iff `J_i(A) = S_i(A)` and `J_j(B) = S_j(B)`
  for all `i, j ≤ r`.
-/

open MvPolynomial Nightfall.Recoverability Nightfall.Composition

set_option linter.deprecated false

namespace Nightfall.Calculus

variable {K : Type*} [Field K]

/-! ## Differential powers -/

section DiffPow

variable {σ : Type*}

/-- Translation `f(x) ↦ f(y + x)`. -/
noncomputable def translate (y : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun k => C (y k) + X k

/-- All coefficients of total degree below `r` vanish. -/
def LowZero (r : ℕ) (G : MvPolynomial σ K) : Prop :=
  ∀ β : σ →₀ ℕ, β.sum (fun _ e => e) < r → G.coeff β = 0

theorem sum_add_deg (x y : σ →₀ ℕ) :
    (x + y).sum (fun _ e => e) = x.sum (fun _ e => e) + y.sum (fun _ e => e) :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem LowZero.mul_left {r : ℕ} {G : MvPolynomial σ K} (h : LowZero r G)
    (F : MvPolynomial σ K) : LowZero r (F * G) := by
  classical
  intro β hβ
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  have h2 := sum_add_deg x.1 x.2
  rw [hx] at h2
  rw [h x.2 (by omega), mul_zero]

theorem LowZero.mul {i j : ℕ} {F G : MvPolynomial σ K} (hF : LowZero i F) (hG : LowZero j G) :
    LowZero (i + j) (F * G) := by
  classical
  intro β hβ
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  have h2 := sum_add_deg x.1 x.2
  rw [hx] at h2
  by_cases h1 : x.1.sum (fun _ e => e) < i
  · rw [hF _ h1, zero_mul]
  · rw [hG _ (by omega), mul_zero]

/-- The differential power `S_r(A)`: polynomials vanishing to order `r` on `A`. -/
noncomputable def diffPow (A : Set (σ → K)) (r : ℕ) : Ideal (MvPolynomial σ K) where
  carrier := {f | ∀ a ∈ A, LowZero r (translate a f)}
  add_mem' := by
    intro f g hf hg a ha β hβ
    rw [map_add, MvPolynomial.coeff_add, hf a ha β hβ, hg a ha β hβ, add_zero]
  zero_mem' := by
    intro a _ β _
    simp
  smul_mem' := by
    intro c f hf a ha
    rw [smul_eq_mul, map_mul]
    exact (hf a ha).mul_left _

theorem mem_diffPow {A : Set (σ → K)} {r : ℕ} {f : MvPolynomial σ K} :
    f ∈ diffPow A r ↔ ∀ a ∈ A, LowZero r (translate a f) := Iff.rfl

theorem diffPow_zero (A : Set (σ → K)) : diffPow A 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ _ hβ => absurd hβ (Nat.not_lt_zero _)

theorem diffPow_antitone (A : Set (σ → K)) : Antitone (diffPow A) :=
  fun _ _ hij _ hf a ha β hβ => hf a ha β (lt_of_lt_of_le hβ hij)

theorem mul_mem_diffPow {A : Set (σ → K)} {i j : ℕ} {f g : MvPolynomial σ K}
    (hf : f ∈ diffPow A i) (hg : g ∈ diffPow A j) : f * g ∈ diffPow A (i + j) := by
  intro a ha
  rw [map_mul]
  exact (hf a ha).mul (hg a ha)

theorem pow_mem_diffPow {A : Set (σ → K)} {g : MvPolynomial σ K} (hg : g ∈ diffPow A 1)
    (ℓ : ℕ) : g ^ ℓ ∈ diffPow A ℓ := by
  induction ℓ with
  | zero => rw [diffPow_zero]; exact Submodule.mem_top
  | succ n ih => rw [pow_succ]; exact mul_mem_diffPow ih hg

theorem coeff_zero_translate (y : σ → K) (f : MvPolynomial σ K) :
    (translate y f).coeff 0 = eval y f := by
  have h1 : (translate y f).coeff 0 = eval (fun _ => (0 : K)) (translate y f) := by
    rw [eval_zero']; rfl
  rw [h1, translate, eval_aeval_mv]
  apply congrArg (fun v => eval v f)
  funext k
  simp

theorem eq_zero_of_deg_lt_one {β : σ →₀ ℕ} (h : β.sum (fun _ e => e) < 1) : β = 0 := by
  classical
  have := card_support_le_degree β
  have h0 : β.support.card = 0 := by omega
  exact Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp h0)

theorem diffPow_one (A : Set (σ → K)) : diffPow A 1 = vanishingIdeal A := by
  ext f
  rw [mem_diffPow, mem_vanishingIdeal]
  constructor
  · intro h a ha
    rw [← coeff_zero_translate]
    exact h a ha 0 (by simp)
  · intro h a ha β hβ
    rw [eq_zero_of_deg_lt_one hβ, coeff_zero_translate]
    exact h a ha

end DiffPow

/-! ## Lemma 12.2: strict decrease -/

section Strict

variable {p : ℕ}

/-- A nonconstant polynomial has a nonzero partial derivative of smaller degree
(characteristic zero). -/
theorem exists_pderiv_lt [CharZero K] {g : MvPolynomial (Fin p) K} (hdeg : g.totalDegree ≠ 0) :
    ∃ i, pderiv i g ≠ 0 ∧ (pderiv i g).totalDegree < g.totalDegree := by
  classical
  have hg0 : g ≠ 0 := by rintro rfl; exact hdeg totalDegree_zero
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
  refine ⟨i, ?_, ?_⟩
  · have hle : Finsupp.single i 1 ≤ β := by
      rw [Finsupp.single_le_iff]; omega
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
  · have hpos : 0 < g.totalDegree := Nat.pos_of_ne_zero hdeg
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

/-- Some element of `I(A)` has a first derivative not vanishing at some point of `A`. -/
theorem exists_point_pderiv [CharZero K] {A : Set (Fin p → K)} (hA : A.Nonempty)
    (hI : vanishingIdeal A ≠ ⊥) :
    ∃ g ∈ vanishingIdeal A, ∃ a ∈ A, ∃ i, eval a (pderiv i g) ≠ 0 := by
  classical
  have hex : ∃ n, ∃ g ∈ vanishingIdeal A, g ≠ 0 ∧ g.totalDegree = n := by
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨_, g, hg, hg0, rfl⟩
  obtain ⟨g, hg, hg0, hgn⟩ := Nat.find_spec hex
  obtain ⟨a0, ha0⟩ := hA
  have hdeg : g.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have h1 := (mem_vanishingIdeal A g).mp hg a0 ha0
    rw [h0, eval_C] at h1
    apply hg0
    rw [h0, h1, map_zero]
  obtain ⟨i, hi0, hlt⟩ := exists_pderiv_lt hdeg
  have hnot : pderiv i g ∉ vanishingIdeal A := by
    intro hmem
    have hmin := Nat.find_min hex (hgn ▸ hlt)
    exact hmin ⟨pderiv i g, hmem, hi0, rfl⟩
  rw [mem_vanishingIdeal] at hnot
  push_neg at hnot
  obtain ⟨a, ha, hne⟩ := hnot
  exact ⟨g, hg, a, ha, i, hne⟩

/-- Restriction to the line `a + t e_i`, as a polynomial in `t`. -/
noncomputable def lineAt (a : Fin p → K) (i : Fin p) : MvPolynomial (Fin p) K →+* Polynomial K :=
  (Polynomial.mapRingHom (eval a)).comp (shiftDir i).toRingHom

theorem lineAt_apply (a : Fin p → K) (i : Fin p) (f : MvPolynomial (Fin p) K) :
    lineAt a i f = (shiftDir i f).map (eval a) := rfl

theorem lineAt_eq_aeval_translate (a : Fin p → K) (i : Fin p) (f : MvPolynomial (Fin p) K) :
    lineAt a i f =
      aeval (fun k => if k = i then (Polynomial.X : Polynomial K) else 0) (translate a f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [lineAt_apply, shiftDir, translate]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P j hP =>
    have hX : lineAt a i (X j) =
        aeval (fun k => if k = i then (Polynomial.X : Polynomial K) else 0) (translate a (X j)) := by
      rw [lineAt_apply]
      simp only [shiftDir, translate, aeval_X, map_add, aeval_C, Polynomial.map_add,
        Polynomial.map_C]
      by_cases hj : j = i
      · simp [hj]
      · simp [hj]
    rw [map_mul (lineAt a i), map_mul (translate a), map_mul (aeval _), hP, hX]

theorem X_pow_dvd_aeval_axis (i : Fin p) {s : ℕ} {G : MvPolynomial (Fin p) K}
    (hG : LowZero s G) :
    (Polynomial.X : Polynomial K) ^ s ∣
      aeval (fun k => if k = i then (Polynomial.X : Polynomial K) else 0) G := by
  classical
  rw [G.as_sum, map_sum]
  apply Finset.dvd_sum
  intro β hβ
  have hdeg : s ≤ β.sum (fun _ e => e) := by
    by_contra hlt
    exact (mem_support_iff.mp hβ) (hG β (by omega))
  rw [aeval_monomial]
  apply Dvd.dvd.mul_left
  refine (pow_dvd_pow _ hdeg).trans ?_
  simp only [Finsupp.prod, Finsupp.sum]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro k _
  apply pow_dvd_pow_of_dvd
  split_ifs
  · exact dvd_refl _
  · exact dvd_zero _

/-- **Lemma 12.2.** In characteristic zero, for `A ≠ ∅` with `I(A) ≠ 0`, the differential
powers strictly decrease: for every `ℓ` some `v ∈ S_ℓ(A)` is not in `S_{ℓ+1}(A)`. -/
theorem diffPow_strict [CharZero K] {A : Set (Fin p → K)} (hA : A.Nonempty) (hI : vanishingIdeal A ≠ ⊥)
    (ℓ : ℕ) : ∃ v ∈ diffPow A ℓ, v ∉ diffPow A (ℓ + 1) := by
  obtain ⟨g, hg, a, ha, i, hne⟩ := exists_point_pderiv hA hI
  have hg1 : g ∈ diffPow A 1 := by rw [diffPow_one]; exact hg
  refine ⟨g ^ ℓ, pow_mem_diffPow hg1 ℓ, fun hmem => ?_⟩
  have hdvd := X_pow_dvd_aeval_axis i (hmem a ha)
  rw [← lineAt_eq_aeval_translate, map_pow] at hdvd
  have hc := shiftDir_coeff i g
  have h0 : (lineAt a i g).coeff 0 = 0 := by
    rw [lineAt_apply, Polynomial.coeff_map, hc.1]
    exact (mem_vanishingIdeal A g).mp hg a ha
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
  have hq0 : q.coeff 0 = eval a (pderiv i g) := by
    have h1 : (lineAt a i g).coeff 1 = eval a (pderiv i g) := by
      rw [lineAt_apply, Polynomial.coeff_map, hc.2]
    rw [hq, Polynomial.coeff_X_mul] at h1
    exact h1
  rw [hq, mul_pow, pow_succ] at hdvd
  have hXq : (Polynomial.X : Polynomial K) ∣ q ^ ℓ :=
    (mul_dvd_mul_iff_left (pow_ne_zero ℓ Polynomial.X_ne_zero)).mp hdvd
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
    ← Polynomial.coeff_zero_eq_eval_zero, hq0] at hXq
  exact hne (pow_eq_zero_iff'.mp hXq).1

/-- **(REG)** `I(A) ⊄ m_a²` for some `a ∈ A`: some `g ∈ I(A)` has a partial derivative not
vanishing at some point of `A`. A named hypothesis; it holds over every perfect field
(`reg_of_perfect`), in particular in characteristic zero (`reg_of_charZero`). -/
def REGProp (A : Set (Fin p → K)) : Prop :=
  ∃ g ∈ vanishingIdeal A, ∃ a ∈ A, ∃ i, eval a (pderiv i g) ≠ 0

theorem reg_of_charZero [CharZero K] {A : Set (Fin p → K)} (hA : A.Nonempty)
    (hI : vanishingIdeal A ≠ ⊥) : REGProp A :=
  exists_point_pderiv hA hI

/-- **Lemma 3.3 over any field, under (REG).** -/
theorem diffPow_strict_reg {A : Set (Fin p → K)} (hR : REGProp A) (ℓ : ℕ) :
    ∃ v ∈ diffPow A ℓ, v ∉ diffPow A (ℓ + 1) := by
  obtain ⟨g, hg, a, ha, i, hne⟩ := hR
  have hg1 : g ∈ diffPow A 1 := by rw [diffPow_one]; exact hg
  refine ⟨g ^ ℓ, pow_mem_diffPow hg1 ℓ, fun hmem => ?_⟩
  have hdvd := X_pow_dvd_aeval_axis i (hmem a ha)
  rw [← lineAt_eq_aeval_translate, map_pow] at hdvd
  have hc := shiftDir_coeff i g
  have h0 : (lineAt a i g).coeff 0 = 0 := by
    rw [lineAt_apply, Polynomial.coeff_map, hc.1]
    exact (mem_vanishingIdeal A g).mp hg a ha
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
  have hq0 : q.coeff 0 = eval a (pderiv i g) := by
    have h1 : (lineAt a i g).coeff 1 = eval a (pderiv i g) := by
      rw [lineAt_apply, Polynomial.coeff_map, hc.2]
    rw [hq, Polynomial.coeff_X_mul] at h1
    exact h1
  rw [hq, mul_pow, pow_succ] at hdvd
  have hXq : (Polynomial.X : Polynomial K) ∣ q ^ ℓ :=
    (mul_dvd_mul_iff_left (pow_ne_zero ℓ Polynomial.X_ne_zero)).mp hdvd
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
    ← Polynomial.coeff_zero_eq_eval_zero, hq0] at hXq
  exact hne (pow_eq_zero_iff'.mp hXq).1

theorem REGProp.nonempty {A : Set (Fin p → K)} (hR : REGProp A) : A.Nonempty := by
  obtain ⟨_, _, a, ha, _⟩ := hR; exact ⟨a, ha⟩

theorem REGProp.ne_bot {A : Set (Fin p → K)} (hR : REGProp A) : vanishingIdeal A ≠ ⊥ := by
  obtain ⟨g, hg, a, _, i, hne⟩ := hR
  intro h
  rw [h, Ideal.mem_bot] at hg
  subst hg
  simp at hne

end Strict

/-! ## `J_r ⊆ S_r` for affine-linear codes -/

section Inclusion

variable [DecidableEq K] {ι σ' : Type*} [Fintype ι]

theorem hamming_le_card [DecidableEq ι] (x y : ι → K) (S : Finset ι)
    (h : ∀ k ∉ S, x k = y k) : hamming x y ≤ S.card := by
  unfold hamming
  calc (∑ k, if x k = y k then 0 else 1) ≤ ∑ k, if k ∈ S then 1 else 0 := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : k ∈ S
        · simp only [hk, if_true]; split_ifs <;> omega
        · simp [hk, h k hk]
    _ = S.card := by simp [Finset.sum_ite_mem]

variable [Infinite K]

/-- Low Taylor coefficients at a point of `Y` of a polynomial vanishing on `E^s(Y)`. -/
theorem lowZero_of_mem_editNbhd {Y : Set (ι → K)} {s : ℕ} {F : MvPolynomial ι K}
    (hF : F ∈ vanishingIdeal (editNbhd Y s)) {y : ι → K} (hy : y ∈ Y) :
    LowZero (s + 1) (translate y F) := by
  classical
  intro β hβ
  set G := translate y F with hGdef
  set S := β.support
  have hS : S.card ≤ s := by
    have := card_support_le_degree β
    show β.support.card ≤ s
    omega
  have hzero : aeval (fun k => if k ∈ S then (X k : MvPolynomial ι K) else 0) G = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_zero, eval_aeval_mv, hGdef, translate, eval_aeval_mv]
    have hpt : (fun k => eval
        (fun k => eval z (if k ∈ S then (X k : MvPolynomial ι K) else 0))
          (C (y k) + X k)) =
        fun k => y k + if k ∈ S then z k else 0 := by
      funext k
      by_cases hk : k ∈ S <;> simp [hk]
    rw [hpt]
    rw [mem_vanishingIdeal] at hF
    apply hF
    refine ⟨y, hy, le_trans (hamming_le_card (fun k => y k + if k ∈ S then z k else 0) y S
      fun k hk => ?_) hS⟩
    simp [hk]
  have := coeff_aeval_kill S G β (subset_refl _)
  rw [hzero] at this
  simpa using this.symm

/-- Substituting homogeneous linear forms keeps low coefficients zero. -/
theorem lowZero_aeval_linear {r : ℕ} {G : MvPolynomial ι K} (hG : LowZero r G)
    (L : ι → MvPolynomial σ' K) (hL : ∀ i, (L i).IsHomogeneous 1) :
    LowZero r (aeval L G) := by
  classical
  intro β hβ
  rw [G.as_sum, map_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hdeg : r ≤ m.sum (fun _ e => e) := by
    by_contra hlt
    exact (mem_support_iff.mp hm) (hG m (by omega))
  have hom : (aeval L (monomial m (G.coeff m))).IsHomogeneous (1 * m.degree) :=
    (isHomogeneous_monomial _ rfl).aeval L hL
  apply hom.coeff_eq_zero
  rw [one_mul]
  have e1 : β.degree = β.sum (fun _ e => e) := rfl
  have e2 : m.degree = m.sum (fun _ e => e) := rfl
  rw [e1, e2]
  omega

/-- An affine-linear code coordinate: `φ_i = b + Σ_{j∈s} c_j x_j`. -/
def IsAffineCode (φ : ι → MvPolynomial σ' K) : Prop :=
  ∀ i, ∃ (b : K) (s : Finset σ') (c : σ' → K), φ i = C b + ∑ j ∈ s, C (c j) * X j

theorem translate_affine {b : K} {s : Finset σ'} {c : σ' → K} (a : σ' → K) :
    translate a (C b + ∑ j ∈ s, C (c j) * X j) =
      C (eval a (C b + ∑ j ∈ s, C (c j) * X j)) + ∑ j ∈ s, C (c j) * X j := by
  simp [translate, mul_add, Finset.sum_add_distrib, map_sum]
  ring

/-- **`J ⊆ S` (SEP Theorem A, differential form).** For an affine-linear code over a field
of characteristic zero, `J_r(A) ⊆ S_r(A)` for every set `A` and every `r`. -/
theorem obstruction_le_diffPow (φ : ι → MvPolynomial σ' K) (hφ : IsAffineCode φ)
    (A : Set (σ' → K)) (r : ℕ) : obstruction φ A r ≤ diffPow A r := by
  classical
  unfold obstruction
  rw [Ideal.map_le_iff_le_comap]
  intro F hF
  rw [Ideal.mem_comap]
  intro a ha
  cases r with
  | zero => intro β hβ; exact absurd hβ (Nat.not_lt_zero _)
  | succ s =>
    choose b t c hbc using hφ
    set L : ι → MvPolynomial σ' K := fun i => ∑ j ∈ t i, C (c i j) * X j with hLdef
    have hL : ∀ i, (L i).IsHomogeneous 1 := fun i =>
      IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
    have htr : translate a (aeval φ F) =
        aeval L (translate (encode φ a) F) := by
      unfold translate
      rw [← AlgHom.comp_apply, comp_aeval, ← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun g => aeval g F) (funext fun i => ?_)
      show translate a (φ i) = _
      rw [hbc i, translate_affine]
      simp only [map_add, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
        algebraMap_eq, encode, hbc i, hLdef]
    rw [htr]
    exact lowZero_aeval_linear (lowZero_of_mem_editNbhd hF ⟨a, ha, rfl⟩) L hL

end Inclusion

end Nightfall.Calculus
