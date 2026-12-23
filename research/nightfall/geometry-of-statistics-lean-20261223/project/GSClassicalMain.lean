import GSFourier
import GSExactMain

/-! Theorem 13.1, Corollary 13.2 and Proposition 13.3. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Lemmas
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Checks of low weight confine a competitor to the code. -/
theorem law_supported {C : Code ι} {k : ℕ} (hk : dualOrder C ≤ k) {q : Word ι → ℝ}
    (hq : IsLaw q) (h : LawAgreement k (uniformLaw C) q) (x : Word ι) (hx : x ∉ C) :
    q x = 0 := by
  obtain ⟨u, hu, hw, hne⟩ := exists_low_dual_sep C hx
  have h1 := fourier_eq_of_agree h (hw.trans hk)
  rw [fourier_uniform_dual hu] at h1
  have h2 : ∑ y, q y * (1 - chr u y) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hq.2]
    show 1 - fourier q u = 0
    rw [← h1, sub_self]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
    mul_nonneg (hq.1 y) (sub_nonneg.mpr (chr_le_one u y)))).mp h2 x (Finset.mem_univ x)
  have h4 : chr u x = -1 := sgn_ne hne
  rw [h4] at h3
  linarith

theorem law_determined (C : Code ι) :
    LawDetermined (max (dualOrder C) (covRadius (dualCode C))) (uniformLaw C) := by
  refine ⟨isLaw_uniform C, fun q hq h => fourier_injective fun u => ?_⟩
  have hs := law_supported (le_max_left _ _) hq h
  obtain ⟨v, hv, hw⟩ := covRadius_spec (dualCode C) u
  rw [← fourier_coset hs hv u, ← fourier_eq_of_agree h (hw.trans (le_max_right _ _)),
    fourier_coset (fun x hx => uniformLaw_off hx) hv u]

theorem lawDetermined_mono {p : Word ι → ℝ} {j k : ℕ} (h : j ≤ k)
    (hj : LawDetermined j p) : LawDetermined k p :=
  ⟨hj.1, fun q hq hag => hj.2 q hq fun A hA => hag A (hA.trans h)⟩

theorem not_determined_dual {C : Code ι} {k : ℕ} (hk : k < dualOrder C) :
    ¬ LawDetermined k (uniformLaw C) := by
  classical
  intro hU
  obtain ⟨x₀, hx₀, hloc⟩ := exists_hidden hk
  let q : Word ι → ℝ := fun x => uniformLaw C (x + x₀)
  have hq : IsLaw q := by
    refine ⟨fun x => (isLaw_uniform C).1 _, ?_⟩
    rw [← (isLaw_uniform C).2]
    exact Equiv.sum_comp (Equiv.addRight x₀) (uniformLaw C)
  have hag : LawAgreement k (uniformLaw C) q := by
    intro A hA
    obtain ⟨c, hc, hcA⟩ := hloc A hA
    funext a
    unfold lawMarginal
    rw [← Equiv.sum_comp (Equiv.addRight (x₀ + c))]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : restrictWord A (x + (x₀ + c)) = restrictWord A x := by
      funext i
      show x i + (x₀ i + c i) = x i
      rw [hcA i i.2, z2_add_self, add_zero]
    have h2 : uniformLaw C (x + (x₀ + c)) = q x := by
      rw [← add_assoc]
      exact uniformLaw_add hc _
    simp only [Equiv.coe_addRight, h1, h2]
  have h := congrFun (hU.2 q hq hag) 0
  have h1 : q 0 = 0 := by
    show uniformLaw C (0 + x₀) = 0
    rw [zero_add, uniformLaw_off hx₀]
  rw [h1, uniformLaw_mem C.zero_mem] at h
  have h2 : (0 : ℝ) < ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹ := by positivity
  linarith

theorem not_determined_cov {C : Code ι} {k : ℕ} (hk : k < covRadius (dualCode C)) :
    ¬ LawDetermined k (uniformLaw C) := by
  classical
  intro hU
  obtain ⟨u, hu⟩ := exists_deep hk
  have hflip : ∀ A : Finset ι, A.card ≤ k → ∃ c ∈ C, (∀ i ∈ A, c i = 0) ∧ chr u c = -1 := by
    intro A hA
    by_contra hall
    push Not at hall
    obtain ⟨v, hv, h⟩ := exists_inside (C := C) (A := A) (u := u) (by
      intro c hc h0
      by_contra hne
      exact hall c hc h0 (sgn_ne hne))
    exact absurd ((wt_le_card A h).trans hA) (not_le.mpr (hu v hv))
  let q : Word ι → ℝ := fun x => uniformLaw C x * (1 + chr u x)
  have hzero : ∀ A : Finset ι, A.card ≤ k → ∀ a : Word A,
      ∑ x : Word ι, (if restrictWord A x = a then uniformLaw C x * chr u x else 0) = 0 := by
    intro A hA a
    obtain ⟨c, hc, hcA, hcu⟩ := hflip A hA
    refine sum_eq_zero_of_flip _ c fun x => ?_
    have h1 : restrictWord A (x + c) = restrictWord A x := by
      funext i
      show x i + c i = x i
      rw [hcA i i.2, add_zero]
    rw [h1, uniformLaw_add hc, chr_add, hcu]
    split_ifs
    · ring
    · rw [neg_zero]
  have hsum : ∑ x, uniformLaw C x * chr u x = 0 := by
    obtain ⟨c, hc, _, hcu⟩ := hflip ∅ (by simp)
    refine sum_eq_zero_of_flip _ c fun x => ?_
    rw [uniformLaw_add hc, chr_add, hcu]
    ring
  have hq : IsLaw q := by
    constructor
    · intro x
      refine mul_nonneg ((isLaw_uniform C).1 x) ?_
      have h := abs_le.mp (abs_chr u x).le
      linarith [h.1]
    · simp only [q, mul_add, mul_one, Finset.sum_add_distrib]
      rw [hsum, (isLaw_uniform C).2, add_zero]
  have hag : LawAgreement k (uniformLaw C) q := by
    intro A hA
    funext a
    have h := hzero A hA a
    unfold lawMarginal
    rw [← add_zero (∑ x : Word ι, if restrictWord A x = a then uniformLaw C x else 0), ← h,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [q]
    split_ifs
    · ring
    · rw [add_zero]
  have h := congrFun (hU.2 q hq hag) 0
  have h0 : chr u 0 = 1 := by
    unfold chr
    simp [sgn_zero]
  have h2 : (0 : ℝ) < ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹ := by positivity
  simp only [q, h0, uniformLaw_mem C.zero_mem] at h
  linarith

theorem determined_iff (C : Code ι) (k : ℕ) :
    LawDetermined k (uniformLaw C) ↔ max (dualOrder C) (covRadius (dualCode C)) ≤ k := by
  refine ⟨fun h => max_le ?_ ?_, fun h => lawDetermined_mono h (law_determined C)⟩
  · by_contra hlt
    exact not_determined_dual (not_le.mp hlt) h
  · by_contra hlt
    exact not_determined_cov (not_le.mp hlt) h

theorem probOrder_eq (C : Code ι) :
    probOrder C = max (dualOrder C) (covRadius (dualCode C)) := by
  refine le_antisymm (Nat.sInf_le (law_determined C)) ?_
  exact (determined_iff C _).mp
    (Nat.sInf_mem (s := {k | LawDetermined k (uniformLaw C)}) ⟨_, law_determined C⟩)

theorem cov_le_spanWeight {C : Code ι} (hC : C ≠ ⊥) (hR : Reached C) :
    covRadius (dualCode C) ≤ spanWeight C := by
  let S : Set (Word ι) := {g | g ∈ C ∧ wt g ≤ spanWeight C ∧ Meets C g}
  obtain ⟨g, hg⟩ : S.Nonempty := by
    by_contra hne
    apply hC
    rw [← show Submodule.span (ZMod 2) S = C from hR, Set.not_nonempty_iff_eq_empty.mp hne,
      Submodule.span_empty]
  exact (covRadius_le_wt hg.2.2).trans hg.2.1

/-! ### Stability -/

theorem stability {C : Code ι} {k : ℕ} (hk : probOrder C ≤ k) {p : Word ι → ℝ} {T : ℝ}
    (hp : IsLaw p) (hT : ∀ A : Finset ι, A.card ≤ k →
      tv (lawMarginal A p) (lawMarginal A (uniformLaw C)) ≤ T) :
    tv p (uniformLaw C) ≤
        (((Fintype.card ι : ℝ) - Module.finrank (ZMod 2) C) +
          Real.sqrt (2 ^ Module.finrank (ZMod 2) C) *
            (((Fintype.card ι : ℝ) - Module.finrank (ZMod 2) C + 2) / 2)) * T := by
  classical
  rw [probOrder_eq] at hk
  have hkD := (le_max_left _ _).trans hk
  have hkc := (le_max_right _ _).trans hk
  set r := Module.finrank (ZMod 2) C with hr
  set R : ℝ := Real.sqrt (2 ^ r) with hRdef
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = 2 ^ r := Real.sq_sqrt (by positivity)
  -- the mass off the code
  let δ : ℝ := ∑ x, if x ∈ C then 0 else p x
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact le_rfl
    · exact hp.1 x
  obtain ⟨v, hvS, _, hvspan⟩ := exists_basis_in (dualCode C)
    {v | v ∈ dualCode C ∧ wt v ≤ dualOrder C} (dualOrder_spec C)
  have hcheck : ∀ j, ∑ x, p x * ((1 - chr (v j) x) / 2) ≤ T := by
    intro j
    have h1 := fourier_close hT ((hvS j).2.trans hkD)
    rw [fourier_uniform_dual (hvS j).1] at h1
    have h2 : ∑ x, p x * ((1 - chr (v j) x) / 2) = (1 - fourier p (v j)) / 2 := by
      have e : 1 - fourier p (v j) = ∑ x, (p x - p x * chr (v j) x) := by
        rw [Finset.sum_sub_distrib, hp.2]
        rfl
      rw [e, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2]
    linarith [(abs_le.mp h1).1]
  have hnn : ∀ j x, 0 ≤ p x * ((1 - chr (v j) x) / 2) := fun j x =>
    mul_nonneg (hp.1 x) (by have := chr_le_one (v j) x; linarith)
  have hδ : δ ≤ ((Fintype.card ι : ℝ) - r) * T := by
    have h1 : δ ≤ ∑ x, ∑ j, p x * ((1 - chr (v j) x) / 2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ C
      · rw [if_pos hx]
        exact Finset.sum_nonneg fun j _ => hnn j x
      · rw [if_neg hx]
        obtain ⟨j, hj⟩ : ∃ j, ∑ i, v j i * x i ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hx
          refine mem_code_of_dual fun u hu => ?_
          rw [← hvspan] at hu
          have hle : Submodule.span (ZMod 2) (Set.range v) ≤ LinearMap.ker (dotWith x) := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨j, rfl⟩
            exact LinearMap.mem_ker.mpr (hall j)
          exact LinearMap.mem_ker.mp (hle hu)
        have h2 : chr (v j) x = -1 := sgn_ne hj
        have h3 := Finset.single_le_sum (fun j _ => hnn j x) (Finset.mem_univ j)
        rw [h2] at h3
        linarith
    rw [Finset.sum_comm] at h1
    refine h1.trans ((Finset.sum_le_sum fun j _ => hcheck j).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 := finrank_dual C
    have h5 : ((Module.finrank (ZMod 2) (dualCode C) : ℕ) : ℝ) + r = Fintype.card ι := by
      exact_mod_cast h4
    rw [← h5]
    ring
  -- the part on the code, recentred
  let μ : Word ι → ℝ := fun x => if x ∈ C then p x else 0
  have hμsum : ∑ x, μ x = 1 - δ := by
    rw [← hp.2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [μ]
    split_ifs <;> ring
  let h : Word ι → ℝ := fun x => μ x - (1 - δ) * uniformLaw C x
  have hoff : ∀ x, x ∉ C → h x = 0 := by
    intro x hx
    simp only [h, μ, if_neg hx, uniformLaw_off hx, mul_zero, sub_zero]
  have hT0 : 0 ≤ T := by
    refine le_trans ?_ (hT ∅ (by simp))
    unfold tv
    positivity
  have hcoef : ∀ u, |fourier h u| ≤ 2 * T + δ := by
    intro u
    obtain ⟨w, hw, hwt⟩ := covRadius_spec (dualCode C) u
    rw [← fourier_coset hoff hw u]
    set u' := u + w
    by_cases hu' : u' ∈ dualCode C
    · rw [fourier_dual hoff hu']
      have h1 : ∑ x, h x = 0 := by
        simp only [h, Finset.sum_sub_distrib]
        rw [← Finset.mul_sum, (isLaw_uniform C).2, hμsum]
        ring
      rw [h1, abs_zero]
      linarith
    · have h1 : fourier h u' = (fourier p u' - fourier (uniformLaw C) u') -
          ∑ x, (if x ∈ C then 0 else p x) * chr u' x := by
        have h2 := fourier_uniform_off hu'
        have h3 : fourier h u' = (∑ x, μ x * chr u' x) -
            (1 - δ) * fourier (uniformLaw C) u' := by
          unfold fourier
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by simp only [h]; ring
        rw [h3, h2, mul_zero, sub_zero, sub_zero]
        unfold fourier
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [μ]
        split_ifs <;> ring
      rw [h1]
      refine (abs_sub _ _).trans (add_le_add (fourier_close hT (hwt.trans hkc)) ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul, abs_chr, mul_one]
      split_ifs
      · rw [abs_zero]
      · exact (abs_of_nonneg (hp.1 x)).le
  have hsq : ∑ x, h x ^ 2 ≤ (2 * T + δ) ^ 2 := by
    have h1 := parseval h
    have h2 : ∑ u : Word ι, fourier h u ^ 2 ≤
        (Fintype.card (Word ι) : ℝ) * (2 * T + δ) ^ 2 := by
      refine (Finset.sum_le_sum fun u _ => sq_le_sq' (abs_le.mp (hcoef u)).1
        (abs_le.mp (hcoef u)).2).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1] at h2
    exact le_of_mul_le_mul_left h2 card_word_pos
  have habs : ∑ x, |h x| ≤ R * (2 * T + δ) := by
    have h1 : ∑ x, |h x| = ∑ x ∈ Finset.univ.filter (fun x : Word ι => x ∈ C), |h x| := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ C
      · rw [if_pos hx]
      · rw [if_neg hx, hoff x hx, abs_zero]
    have h2 : (∑ x, |h x|) ^ 2 ≤ (R * (2 * T + δ)) ^ 2 := by
      rw [h1]
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      rw [card_code, mul_pow, hRsq]
      push_cast
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [sq_abs]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun x _ _ => sq_nonneg _).trans hsq
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (mul_nonneg hR0 (by linarith)))
  have hfinal : ∑ x, |p x - uniformLaw C x| ≤ δ + ∑ x, |h x| + δ := by
    have h1 : ∀ x, |p x - uniformLaw C x| ≤
        (if x ∈ C then 0 else p x) + |h x| + δ * uniformLaw C x := by
      intro x
      by_cases hx : x ∈ C
      · have e : p x - uniformLaw C x = h x - δ * uniformLaw C x := by
          simp only [h, μ, if_pos hx]
          ring
        rw [if_pos hx, zero_add, e]
        refine (abs_sub _ _).trans (add_le_add le_rfl (le_of_eq ?_))
        exact abs_of_nonneg (mul_nonneg hδ0 ((isLaw_uniform C).1 x))
      · rw [if_neg hx, uniformLaw_off hx, hoff x hx, sub_zero, abs_zero, mul_zero, add_zero,
          add_zero, abs_of_nonneg (hp.1 x)]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      (isLaw_uniform C).2, mul_one]
  unfold tv
  have h6 : R * δ ≤ R * (((Fintype.card ι : ℝ) - r) * T) := mul_le_mul_of_nonneg_left hδ hR0
  nlinarith [hfinal, habs, h6, hδ]

end Lemmas

theorem classicalOrder : claimClassicalOrder := by
  intro ι _ _ C
  exact ⟨probOrder_eq C, determined_iff C⟩

theorem classicalQuantum : claimClassicalQuantum := by
  intro ι _ _ C hC hR
  have hcov := cov_le_spanWeight hC hR
  obtain ⟨hw, hc, _⟩ := worstPhase ι C hC hR
  have hp := probOrder_eq C
  refine ⟨hcov, by rw [hw, hp]; omega, by rw [hc, hp]; omega, fun h => ?_, fun hI => ?_⟩
  · have hD := dual_le_of_not_carries hC hR h
    exact ⟨by rw [hw]; omega, by rw [hp]; omega⟩
  · obtain ⟨c, hc, hc0, hw⟩ := exists_minWord hC
    rw [← hw]
    exact covRadius_le_wt (hI c hc hc0)

theorem classicalStability : claimClassicalStability := by
  intro ι _ _ C k hk p T hp hT
  exact stability hk hp hT

end Nightfall.GeometryOfStatistics
