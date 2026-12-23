import GSFoldIdeal

/-! The certificate threshold of a code is its minimum distance (Tohaneanu's theorem).
Proofs taken unchanged from the umbrella package (`Nightfall/Flagship/PointThreshold.lean`). -/

open MvPolynomial Finset

set_option linter.unusedSectionVars false

namespace Nightfall.Flagship

variable {K : Type} [Field K] {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

theorem eval_form (G : σ → ι → K) (x : σ → K) (i : ι) :
    eval x (form G i) = codeword G x i := by
  simp [form, codeword, map_sum]

theorem form_mem_origin (G : σ → ι → K) (i : ι) : form G i ∈ originIdeal σ K := by
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem foldIdeal_le_pow (G : σ → ι → K) (s : Finset ι) (r : ℕ) :
    foldIdeal G s r ≤ originIdeal σ K ^ r := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨T, ⟨-, hT⟩, rfl⟩
  have h := Ideal.prod_mem_prod (s := T) (I := fun _ => originIdeal σ K)
    (x := fun i => form G i) (fun i _ => form_mem_origin G i)
  simpa [Finset.prod_const, hT] using h

/-- The codeword map as a linear map. -/
noncomputable def codeMap (G : σ → ι → K) (s : Finset ι) : (σ → K) →ₗ[K] (s → K) where
  toFun x i := codeword G x i
  map_add' x y := by ext i; simp [codeword, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i; simp [codeword, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

/-- If no nonzero message vanishes on all of `s`, the forms of `s` span every coordinate. -/
theorem X_mem_span_forms (G : σ → ι → K) (s : Finset ι)
    (h : ∀ x : σ → K, x ≠ 0 → ∃ i ∈ s, codeword G x i ≠ 0) (j : σ) :
    (X j : MvPolynomial σ K) ∈ Ideal.span (form G '' (s : Set ι)) := by
  have hker : LinearMap.ker (codeMap G s) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
    by_contra hne
    obtain ⟨i, hi, hci⟩ := h x hne
    exact hci (congrFun hx ⟨i, hi⟩)
  obtain ⟨g, hg⟩ := (codeMap G s).exists_leftInverse_of_injective hker
  -- the coefficients c_i = (g e_i)_j
  set c : s → K := fun i => g (fun j' => if i = j' then 1 else 0) j
  have key : ∀ x : σ → K, x j = ∑ i : s, codeword G x i * c i := by
    intro x
    have hx : x = g (codeMap G s x) := by
      have := congrArg (fun f => f x) hg; simpa using this.symm
    conv_lhs => rw [hx]
    rw [LinearMap.pi_apply_eq_sum_univ g (codeMap G s x)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
    rfl
  have hpoly : (X j : MvPolynomial σ K) = ∑ i : s, C (c i) * form G i := by
    have hcoef : ∀ k : σ, (if k = j then (1 : K) else 0) = ∑ i : s, G k i * c i := by
      intro k
      have := key (Pi.single k 1)
      simp only [codeword] at this
      simpa [Pi.single_apply, eq_comm, Finset.sum_ite_eq', mul_comm] using this
    simp only [form, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : (X j : MvPolynomial σ K) = ∑ k : σ, C (if k = j then (1 : K) else 0) * X k := by
      simp
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcoef k, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]; ring
  rw [hpoly]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, i.2, rfl⟩)

theorem wt_erase_ge (G : σ → ι → K) (s : Finset ι) (i : ι) (x : σ → K) :
    wt G s x ≤ wt G (s.erase i) x + 1 := by
  classical
  unfold wt
  rw [Finset.filter_erase]
  have := Finset.pred_card_le_card_erase (s := s.filter fun i => codeword G x i ≠ 0) (a := i)
  omega

/-- **Sufficiency.** If every nonzero codeword has weight at least `r` on `s`, the `r`-fold
products of the forms of `s` generate `𝔪^r`. -/
theorem pow_le_foldIdeal (G : σ → ι → K) :
    ∀ (r : ℕ) (s : Finset ι), (∀ x : σ → K, x ≠ 0 → r ≤ wt G s x) →
      originIdeal σ K ^ r ≤ foldIdeal G s r := by
  intro r
  induction r with
  | zero =>
    intro s _
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, eq_top_iff, ← Ideal.span_singleton_one]
    refine Ideal.span_mono ?_
    rintro _ rfl
    exact ⟨∅, ⟨Finset.empty_subset _, rfl⟩, by simp⟩
  | succ r ih =>
    intro s hs
    have hspan : originIdeal σ K ≤ Ideal.span (form G '' (s : Set ι)) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      refine X_mem_span_forms G s (fun x hx => ?_) j
      have h1 := hs x hx
      classical
      have : 0 < (s.filter fun i => codeword G x i ≠ 0).card := by
        unfold wt at h1; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.1 this
      exact ⟨i, (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩
    rw [pow_succ]
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    have hb' := hspan hb
    clear hb
    induction hb' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      have hIH := ih (s.erase i) (fun x hx => by
        have := hs x hx; have := wt_erase_ge G s i x; omega) ha
      -- a ∈ fold(s \ i, r); multiply by ℓ_i
      have hmul : foldIdeal G (s.erase i) r * Ideal.span {form G i} ≤ foldIdeal G s (r + 1) := by
        rw [foldIdeal, Ideal.span_mul_span]
        refine Ideal.span_le.2 ?_
        rintro _ ⟨_, ⟨T, ⟨hTs, hTc⟩, rfl⟩, _, rfl, rfl⟩
        have hiT : i ∉ T := fun h => by simpa using hTs h
        refine Ideal.subset_span ⟨insert i T, ⟨?_, ?_⟩, ?_⟩
        · intro t ht
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact hi
          · exact Finset.mem_of_mem_erase (hTs ht)
        · rw [Finset.card_insert_of_notMem hiT, hTc]
        · show ∏ t ∈ insert i T, form G t = (∏ t ∈ T, form G t) * form G i
          rw [Finset.prod_insert hiT, mul_comm]
      exact hmul (Ideal.mul_mem_mul hIH (Ideal.mem_span_singleton_self _))
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy =>
      rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hy


/-- **Necessity.** A nonzero message of weight `< r` on `s` gives `x_j^r ∉ J`, so
`𝔪^r ⊄ foldIdeal`. -/
theorem pow_not_le_foldIdeal (G : σ → ι → K) (s : Finset ι) (r : ℕ) (x : σ → K) (hx : x ≠ 0)
    (hw : wt G s x < r) : ¬ originIdeal σ K ^ r ≤ foldIdeal G s r := by
  classical
  intro h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have hXmem : (X j : MvPolynomial σ K) ∈ originIdeal σ K := Ideal.subset_span ⟨j, rfl⟩
  have hXj : (X j : MvPolynomial σ K) ^ r ∈ foldIdeal G s r := h (Ideal.pow_mem_pow hXmem r)
  have hker : foldIdeal G s r ≤ RingHom.ker (eval x) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨T, ⟨hTs, hTc⟩, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_prod, eval_form]
    rw [Finset.prod_eq_zero_iff]
    by_contra hall
    push Not at hall
    have hsub : T ⊆ s.filter fun i => codeword G x i ≠ 0 := fun i hi =>
      Finset.mem_filter.2 ⟨hTs hi, hall i hi⟩
    have := Finset.card_le_card hsub
    unfold wt at hw
    omega
  have := hker hXj
  rw [RingHom.mem_ker, map_pow, eval_X] at this
  have hr : r ≠ 0 := by
    intro hr0; subst hr0; simp [wt] at hw
  exact hj (by simpa using (pow_eq_zero_iff hr).1 this)

/-- **F1 (point threshold = minimum distance).** The `r`-fold product ideal of the code is `𝔪^r`
iff every nonzero codeword has weight at least `r`. -/
theorem foldIdeal_eq_pow_iff (G : σ → ι → K) (r : ℕ) :
    foldIdeal G Finset.univ r = originIdeal σ K ^ r ↔
      ∀ x : σ → K, x ≠ 0 → r ≤ wt G Finset.univ x := by
  constructor
  · intro h x hx
    by_contra hlt
    exact pow_not_le_foldIdeal G _ r x hx (by omega) h.ge
  · intro h
    exact le_antisymm (foldIdeal_le_pow G _ r) (pow_le_foldIdeal G r _ h)


end Nightfall.Flagship
