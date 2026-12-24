import Nightfall.RCPP.HomogeneousObstruction
import Nightfall.RCPP.InvariantCertificates

/-!
# The degree-`r` certificates are exactly the invariant spread forms (RCPP Lemma 1.1 (b))

Let `Y` be a linear subspace of words (closed under addition and scalars). A form `F` of degree
`r ≥ 1` vanishes on the edit chain `Z_r(Y)` iff it is `Y`-translation invariant and each of its
monomials uses at least `r` coordinates (in degree `r`: the `Y`-invariant multilinear forms).
For a linear code with surjective pullback, the degree-`r` part of `J_r` is therefore the image of
these forms, and `J_r = P` for any ideal `J_r ≤ P` generated in degree `r` iff every degree-`r`
element of `P` is such an image. With `P = I(W)^r` this is the nonreduced criterion of Thm 1.2 (2).
-/

open MvPolynomial Nightfall.Composition Nightfall.Calculus Nightfall.Recoverability

set_option linter.unusedSectionVars false

namespace Nightfall.RCPP

variable {K : Type} [Field K]

section Top

variable {σ : Type}

theorem homogeneousComponent_mul_of_totalDegree_le {i j : ℕ} {P Q : MvPolynomial σ K}
    (hP : P.totalDegree ≤ i) (hQ : Q.totalDegree ≤ j) :
    homogeneousComponent (i + j) (P * Q) =
      homogeneousComponent i P * homogeneousComponent j Q := by
  classical
  ext β
  rw [coeff_homogeneousComponent]
  split_ifs with hβ
  · rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hdeg : x.1.degree + x.2.degree = i + j := by rw [← map_add, hx, hβ]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = i
    · have h2 : x.2.degree = j := by omega
      simp [h1, h2]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
      rcases Nat.lt_or_gt_of_ne h1 with h | h
      · have : P.coeff x.1 * Q.coeff x.2 = P.coeff x.1 * 0 := by
          congr 1
          by_contra hne
          have := le_totalDegree (mem_support_iff.mpr hne)
          rw [deg_sum_eq] at this; omega
        rw [this, mul_zero]
      · have : P.coeff x.1 = 0 := by
          by_contra hne
          have := le_totalDegree (mem_support_iff.mpr hne)
          rw [deg_sum_eq] at this; omega
        rw [this, zero_mul]
  · symm
    exact ((homogeneousComponent_isHomogeneous i P).mul
      (homogeneousComponent_isHomogeneous j Q)).coeff_eq_zero hβ

theorem homogeneousComponent_pow_of_totalDegree_le {d : ℕ} {P : MvPolynomial σ K}
    (hP : P.totalDegree ≤ d) (n : ℕ) :
    homogeneousComponent (n * d) (P ^ n) = homogeneousComponent d P ^ n ∧
      (P ^ n).totalDegree ≤ n * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (n + 1) * d = n * d + d := by ring
    rw [e, pow_succ, pow_succ, homogeneousComponent_mul_of_totalDegree_le ih.2 hP, ih.1]
    exact ⟨rfl, (totalDegree_mul _ _).trans (Nat.add_le_add ih.2 hP)⟩

theorem homogeneousComponent_prod_of_totalDegree_le {α : Type} (s : Finset α)
    (f : α → MvPolynomial σ K) (d : α → ℕ) (hf : ∀ a ∈ s, (f a).totalDegree ≤ d a) :
    homogeneousComponent (∑ a ∈ s, d a) (∏ a ∈ s, f a) = ∏ a ∈ s, homogeneousComponent (d a) (f a) ∧
      (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, d a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hfa := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      homogeneousComponent_mul_of_totalDegree_le hfa ih'.2, ih'.1]
    exact ⟨rfl, (totalDegree_mul _ _).trans (Nat.add_le_add hfa ih'.2)⟩

theorem translate_monomial_top (u : σ → K) (m : σ →₀ ℕ) (c : K) :
    homogeneousComponent m.degree (translate u (monomial m c)) = monomial m c ∧
      (translate u (monomial m c)).totalDegree ≤ m.degree := by
  classical
  have hlin : ∀ k, (C (u k) + X k : MvPolynomial σ K).totalDegree ≤ 1 := fun k =>
    (totalDegree_add _ _).trans (by simp [totalDegree_C, totalDegree_X])
  have hc1 : ∀ k, homogeneousComponent 1 (C (u k) + X k : MvPolynomial σ K) = X k := by
    intro k
    rw [map_add, homogeneousComponent_of_mem (isHomogeneous_C σ (u k)),
      homogeneousComponent_eq_self (isHomogeneous_X K k)]
    simp
  have hpow : ∀ k ∈ m.support,
      homogeneousComponent (m k) ((C (u k) + X k : MvPolynomial σ K) ^ m k) = X k ^ m k ∧
        ((C (u k) + X k : MvPolynomial σ K) ^ m k).totalDegree ≤ m k := by
    intro k _
    have := homogeneousComponent_pow_of_totalDegree_le (hlin k) (m k)
    rw [mul_one, hc1] at this
    exact this
  have hprod := homogeneousComponent_prod_of_totalDegree_le m.support
    (fun k => (C (u k) + X k : MvPolynomial σ K) ^ m k) (fun k => m k) (fun k hk => (hpow k hk).2)
  have hdeg : m.degree = ∑ k ∈ m.support, m k := Finsupp.degree_apply m
  have htr : translate u (monomial m c) =
      C c * ∏ k ∈ m.support, (C (u k) + X k : MvPolynomial σ K) ^ m k := by
    rw [translate, aeval_monomial, Finsupp.prod]; rfl
  rw [htr, hdeg]
  refine ⟨?_, (totalDegree_mul _ _).trans ?_⟩
  · rw [homogeneousComponent_C_mul, hprod.1, Finset.prod_congr rfl fun k hk => (hpow k hk).1,
      monomial_eq, Finsupp.prod]
  · rw [totalDegree_C, zero_add]; exact hprod.2

/-- Translating a form of degree `r` keeps its degree-`r` part and adds only lower terms. -/
theorem translate_homogeneous_top (u : σ → K) {r : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsHomogeneous r) :
    homogeneousComponent r (translate u F) = F ∧ (translate u F).totalDegree ≤ r := by
  classical
  rw [F.as_sum, map_sum, map_sum]
  constructor
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m.degree = r := by
      have := hF (mem_support_iff.mp hm)
      rw [← this, Finsupp.degree_eq_weight_one]; rfl
    rw [← hm']; exact (translate_monomial_top u m _).1
  · refine totalDegree_finsetSum_le fun m hm => ?_
    have hm' : m.degree = r := by
      have := hF (mem_support_iff.mp hm)
      rw [← this, Finsupp.degree_eq_weight_one]; rfl
    rw [← hm']; exact (translate_monomial_top u m _).2

theorem card_support_le_degree (m : σ →₀ ℕ) : m.support.card ≤ m.degree := by
  rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

end Top

section Edit

variable [DecidableEq K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eval_kill (S : Finset ι) (F : MvPolynomial ι K) (x : ι → K) :
    eval x (aeval (fun k => if k ∈ S then (X k : MvPolynomial ι K) else 0) F) =
      eval (fun k => if k ∈ S then x k else 0) F := by
  rw [eval_aeval_mv]
  apply congrArg (fun v => eval v F)
  funext k
  by_cases hk : k ∈ S <;> simp [hk]

/-- A polynomial vanishing at every word with at most `s` nonzero coordinates has every monomial
involving more than `s` coordinates. -/
theorem spread_of_vanish_low [Infinite K] {F : MvPolynomial ι K} {s : ℕ}
    (h : ∀ e : ι → K, (Finset.univ.filter fun i => e i ≠ 0).card ≤ s → eval e F = 0) :
    SpreadAtLeast F (s + 1) := by
  intro m hm
  by_contra hlt
  push Not at hlt
  set S := m.support
  have hG : aeval (fun k => if k ∈ S then (X k : MvPolynomial ι K) else 0) F = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [eval_kill, map_zero]
    apply h
    refine le_trans (Finset.card_le_card ?_) (Nat.lt_succ_iff.mp hlt)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hiS
    exact hi (if_neg hiS)
  have := Nightfall.Recoverability.coeff_aeval_kill S F m (subset_refl _)
  rw [hG] at this
  exact (mem_support_iff.mp hm) (by simpa using this.symm)

/-- Low-weight words lie in the edit chain of a set containing `0`. -/
theorem low_mem_editChain {Y : Set (ι → K)} (h0 : (0 : ι → K) ∈ Y) {s : ℕ} (e : ι → K)
    (he : (Finset.univ.filter fun i => e i ≠ 0).card ≤ s) : e ∈ editChain Y (s + 1) := by
  refine ⟨0, h0, ?_⟩
  rw [← card_nonzero_sub_le_hamming, sub_zero]; exact he

theorem spread_of_mem_editChain [Infinite K] {Y : Set (ι → K)} (h0 : (0 : ι → K) ∈ Y) {s : ℕ}
    {F : MvPolynomial ι K} (hF : F ∈ vanishingIdeal (editChain Y (s + 1))) :
    SpreadAtLeast F (s + 1) :=
  spread_of_vanish_low fun e he => (mem_vanishingIdeal _ F).mp hF e (low_mem_editChain h0 e he)

theorem translate_mem_vanishingIdeal_editChain {Y : Set (ι → K)}
    (hadd : ∀ y ∈ Y, ∀ u ∈ Y, y + u ∈ Y) {u : ι → K} (hu : u ∈ Y) {r : ℕ}
    {F : MvPolynomial ι K} (hF : F ∈ vanishingIdeal (editChain Y r)) :
    translate u F ∈ vanishingIdeal (editChain Y r) := by
  rw [mem_vanishingIdeal] at hF ⊢
  intro z hz
  have hev : eval z (translate u F) = eval (u + z) F := by
    rw [translate, eval_aeval_mv]; apply congrArg (fun v => eval v F); funext k; simp
  rw [hev]
  apply hF
  cases r with
  | zero => exact absurd hz (Set.notMem_empty z)
  | succ s =>
    obtain ⟨y, hy, hd⟩ := hz
    refine ⟨u + y, hadd u hu y hy |> fun h => by simpa [add_comm] using hadd y hy u hu, ?_⟩
    have : hamming (u + z) (u + y) = hamming z y := by
      unfold hamming; congr 1; funext i; simp
    rw [this]; exact hd

/-- **Degree-`r` certificates are invariant (RCPP Lemma 1.1 (b), necessity).** For a linear
subspace `Y` of words over an infinite field, a form of degree `r` vanishing on `Z_r(Y)` is
`Y`-translation invariant and every monomial uses at least `r` coordinates. -/
theorem invariant_spread_of_mem [Infinite K] {Y : Set (ι → K)} (h0 : (0 : ι → K) ∈ Y)
    (hadd : ∀ y ∈ Y, ∀ u ∈ Y, y + u ∈ Y) (hcone : IsCone Y) {r : ℕ} (hr : 1 ≤ r)
    {F : MvPolynomial ι K} (hFh : F.IsHomogeneous r)
    (hF : F ∈ vanishingIdeal (editChain Y r)) :
    TranslationInvariant F Y ∧ SpreadAtLeast F r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  refine ⟨?_, spread_of_mem_editChain h0 hF⟩
  intro u hu z
  set G := translate u F - F
  have hGmem : G ∈ vanishingIdeal (editChain Y (s + 1)) :=
    Ideal.sub_mem _ (translate_mem_vanishingIdeal_editChain hadd hu hF) hF
  have htop := translate_homogeneous_top u hFh
  have hcomp : ∀ n, homogeneousComponent n G = 0 := by
    intro n
    by_cases hn : s + 1 ≤ n
    · rcases Nat.eq_or_lt_of_le hn with h | h
      · rw [← h, map_sub, htop.1, homogeneousComponent_eq_self hFh, sub_self]
      · rw [map_sub, homogeneousComponent_eq_zero _ _ (by omega),
          homogeneousComponent_of_mem hFh, if_neg (by omega), sub_zero]
    · have hmem := homClosed_vanishingIdeal (isCone_editChain hcone (s + 1)) G hGmem n
      have hsp := spread_of_mem_editChain h0 hmem
      ext m
      rw [AddMonoidAlgebra.coeff_zero]
      by_contra hne
      have hm : m ∈ (homogeneousComponent n G).support := mem_support_iff.mpr hne
      have h1 := hsp m hm
      have h2 := card_support_le_degree m
      have h3 : m.degree = n := by
        have := (homogeneousComponent_isHomogeneous n G) (mem_support_iff.mp hm)
        rw [← this, Finsupp.degree_eq_weight_one]; rfl
      omega
  have hG0 : G = 0 := by
    rw [← sum_homogeneousComponent G]
    exact Finset.sum_eq_zero fun n _ => hcomp n
  have hev : eval z G = eval (u + z) F - eval z F := by
    simp only [G, map_sub]
    rw [translate, eval_aeval_mv]
    congr 1
    apply congrArg (fun v => eval v F); funext k; simp
  rw [hG0, map_zero] at hev
  rw [add_comm]; exact (sub_eq_zero.mp hev.symm)

/-- **RCPP Lemma 1.1 (b) in degree `r`.** -/
theorem mem_vanishingIdeal_editChain_iff [Infinite K] {Y : Set (ι → K)} (h0 : (0 : ι → K) ∈ Y)
    (hadd : ∀ y ∈ Y, ∀ u ∈ Y, y + u ∈ Y) (hcone : IsCone Y) {r : ℕ} (hr : 1 ≤ r)
    {F : MvPolynomial ι K} (hFh : F.IsHomogeneous r) :
    F ∈ vanishingIdeal (editChain Y r) ↔ TranslationInvariant F Y ∧ SpreadAtLeast F r :=
  ⟨invariant_spread_of_mem h0 hadd hcone hr hFh,
    fun h => mem_vanishingIdeal_editChain F h.1 h.2⟩

end Edit

section Criterion

variable [DecidableEq K] {ι σ : Type} [Fintype ι] [DecidableEq ι]

/-- Substituting linear forms commutes with homogeneous components. -/
theorem homogeneousComponent_aeval_linear (φ : ι → MvPolynomial σ K)
    (hφ : ∀ i, (φ i).IsHomogeneous 1) (g : MvPolynomial ι K) (n : ℕ) :
    homogeneousComponent n (aeval φ g) = aeval φ (homogeneousComponent n g) := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent g]
  rw [map_sum, map_sum]
  have hh : ∀ m, (aeval φ (homogeneousComponent m g)).IsHomogeneous m := by
    intro m
    have := (homogeneousComponent_isHomogeneous m g).aeval φ hφ
    rwa [one_mul] at this
  rw [Finset.sum_eq_single n]
  · exact homogeneousComponent_eq_self (hh n)
  · intro m _ hmn
    rw [homogeneousComponent_of_mem (hh m), if_neg (Ne.symm hmn)]
  · intro hn
    have hlt : g.totalDegree < n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn
    rw [homogeneousComponent_eq_zero n g hlt, map_zero, map_zero]

/-- A linear possibility space: closed under addition and scalars. -/
def IsSubspaceSet {τ : Type} (A : Set (τ → K)) : Prop :=
  (0 : τ → K) ∈ A ∧ (∀ a ∈ A, ∀ b ∈ A, a + b ∈ A) ∧ IsCone A

theorem isSubspaceSet_encode_image (φ : ι → MvPolynomial σ K) (hφ : ∀ i, (φ i).IsHomogeneous 1)
    {A : Set (σ → K)} (hA : IsSubspaceSet A) : IsSubspaceSet (encode φ '' A) := by
  obtain ⟨h0, hadd, hcone⟩ := hA
  refine ⟨⟨0, h0, ?_⟩, ?_, isCone_encode_image φ hφ hcone⟩
  · funext i
    have := (hφ i).eval_smul (0 : K) (0 : σ → K)
    simp only [zero_smul, zero_pow one_ne_zero, zero_mul] at this
    simpa [encode] using this
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨a + b, hadd a ha b hb, ?_⟩
    funext i
    simp only [encode, Pi.add_apply]
    -- linear forms are additive: use the coefficient expansion
    have hlin : ∀ x y : σ → K, eval (x + y) (φ i) = eval x (φ i) + eval y (φ i) := by
      intro x y
      rw [(φ i).as_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hdeg : m.degree = 1 := by
        have := hφ i (mem_support_iff.mp hm)
        rw [← this, Finsupp.degree_eq_weight_one]; rfl
      obtain ⟨k, hk⟩ : ∃ k, m = Finsupp.single k 1 := by
        rw [Finsupp.degree_apply] at hdeg
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (by
          have h1 := card_support_le_degree m
          rw [Finsupp.degree_apply] at h1
          have h2 : m.support.Nonempty := by
            by_contra he
            rw [Finset.not_nonempty_iff_eq_empty] at he
            rw [he, Finset.sum_empty] at hdeg; omega
          have := h2.card_pos
          omega : m.support.card = 1)
        refine ⟨k, ?_⟩
        ext j
        by_cases hj : j = k
        · subst hj
          have := hdeg
          rw [hk, Finset.sum_singleton] at this
          simp [this]
        · have : j ∉ m.support := by rw [hk]; simpa using hj
          rw [Finsupp.notMem_support_iff.mp this]; simp [Finsupp.single_apply, Ne.symm hj]
      subst hk
      simp [eval_monomial, mul_add]
    rw [hlin]

/-- **The degree-`r` part of `J_r` (RCPP Lemma 1.1 (b) and Thm 1.2 (2)).** For a linear code with
surjective pullback (`Φ` injective) and a linear possibility space, the degree-`r` elements of
`J_r` are exactly the pullbacks of the `Φ(A)`-invariant forms of degree `r` whose monomials use
at least `r` coordinates. -/
theorem mem_topPart_obstruction_iff [Infinite K] (φ : ι → MvPolynomial σ K)
    (hφ : ∀ i, (φ i).IsHomogeneous 1) (hsurj : Function.Surjective (aeval (R := K) φ))
    {A : Set (σ → K)} (hA : IsSubspaceSet A) {r : ℕ} (hr : 1 ≤ r) (f : MvPolynomial σ K) :
    f ∈ topPart (obstruction φ A r) r ↔
      ∃ F : MvPolynomial ι K, F.IsHomogeneous r ∧ TranslationInvariant F (encode φ '' A) ∧
        SpreadAtLeast F r ∧ f = aeval φ F := by
  obtain ⟨h0, hadd, hcone⟩ := isSubspaceSet_encode_image φ hφ hA
  constructor
  · rintro ⟨hfJ, hfh⟩
    have hfJ' : f ∈ obstruction φ A r := hfJ
    obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hfJ'
    have hcl := homClosed_vanishingIdeal (isCone_editChain hcone r) g hg r
    obtain ⟨hinv, hsp⟩ := invariant_spread_of_mem h0 hadd hcone hr
      (homogeneousComponent_isHomogeneous r g) hcl
    refine ⟨homogeneousComponent r g, homogeneousComponent_isHomogeneous r g, hinv, hsp, ?_⟩
    rw [← homogeneousComponent_aeval_linear φ hφ g r]
    exact (homogeneousComponent_eq_self hfh).symm
  · rintro ⟨F, hFh, hinv, hsp, rfl⟩
    refine ⟨aeval_mem_obstruction φ A F hinv hsp, ?_⟩
    have := hFh.aeval φ hφ
    rwa [one_mul] at this

/-- **Nonreduced criterion (RCPP Thm 1.2 (2), closing step).** Let `P` be an ideal generated
by its degree-`r` elements with `J_r ≤ P` (for `P = I(W)^r`: Lemma 1.1 (c) and generation of
`I(W)^r` by products of `r` linear forms). Then `J_r = P` iff every degree-`r` element of `P` is
the pullback of a `Φ(A)`-invariant form of degree `r` whose monomials use at least `r`
coordinates. -/
theorem obstruction_eq_iff [Infinite K] (φ : ι → MvPolynomial σ K)
    (hφ : ∀ i, (φ i).IsHomogeneous 1) (hsurj : Function.Surjective (aeval (R := K) φ))
    {A : Set (σ → K)} (hA : IsSubspaceSet A) {r : ℕ} (hr : 1 ≤ r)
    (P : Ideal (MvPolynomial σ K)) (hJP : obstruction φ A r ≤ P)
    (hgen : P = Ideal.span {f | f ∈ P ∧ f.IsHomogeneous r}) :
    obstruction φ A r = P ↔
      ∀ f ∈ P, f.IsHomogeneous r → ∃ F : MvPolynomial ι K, F.IsHomogeneous r ∧
        TranslationInvariant F (encode φ '' A) ∧ SpreadAtLeast F r ∧ f = aeval φ F := by
  constructor
  · intro heq f hf hfh
    rw [← heq] at hf
    exact (mem_topPart_obstruction_iff φ hφ hsurj hA hr f).mp ⟨hf, hfh⟩
  · intro h
    refine le_antisymm hJP ?_
    rw [hgen, Ideal.span_le]
    rintro f ⟨hf, hfh⟩
    exact ((mem_topPart_obstruction_iff φ hφ hsurj hA hr f).mpr (h f hf hfh)).1

/-- Powers of an ideal generated by linear forms are generated in their degree. -/
theorem span_linear_pow_gen {L : Set (MvPolynomial σ K)} (hL : ∀ l ∈ L, l.IsHomogeneous 1)
    (r : ℕ) :
    Ideal.span L ^ r = Ideal.span {f | f ∈ Ideal.span L ^ r ∧ f.IsHomogeneous r} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr fun f hf => hf.1)
  induction r with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨by simp, isHomogeneous_one σ K⟩
  | succ r ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨h, ⟨hhP, hhh⟩, l, hl, rfl⟩
    refine Ideal.subset_span ⟨?_, hhh.mul (hL l hl)⟩
    exact Ideal.mul_mem_mul hhP (Ideal.subset_span hl)

/-- **Nonreduced criterion for `I(W)^r`.** With `P = (L)^r` for linear forms `L` cutting out
`W` and `J_r ≤ P` (RCPP Lemma 1.1 (c)), `J_r(W) = I(W)^r` iff every degree-`r` element of
`(L)^r` is the pullback of an invariant spread-`r` form. -/
theorem obstruction_eq_span_pow_iff [Infinite K] (φ : ι → MvPolynomial σ K)
    (hφ : ∀ i, (φ i).IsHomogeneous 1) (hsurj : Function.Surjective (aeval (R := K) φ))
    {A : Set (σ → K)} (hA : IsSubspaceSet A) {r : ℕ} (hr : 1 ≤ r)
    {L : Set (MvPolynomial σ K)} (hL : ∀ l ∈ L, l.IsHomogeneous 1)
    (hJP : obstruction φ A r ≤ Ideal.span L ^ r) :
    obstruction φ A r = Ideal.span L ^ r ↔
      ∀ f ∈ Ideal.span L ^ r, f.IsHomogeneous r → ∃ F : MvPolynomial ι K, F.IsHomogeneous r ∧
        TranslationInvariant F (encode φ '' A) ∧ SpreadAtLeast F r ∧ f = aeval φ F :=
  obstruction_eq_iff φ hφ hsurj hA hr _ hJP (span_linear_pow_gen hL r)

end Criterion

end Nightfall.RCPP
