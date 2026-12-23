import DSPointThreshold

/-!
# Point threshold equals minimum distance (umbrella v2.0, §F1), full statement

* `maxIdeal_le_span_of_noCommonZero`: if no nonzero point annihilates all forms indexed by `U`,
  then those forms generate an ideal containing `𝔪`. Each variable is a linear combination of
  them, via a left inverse of the evaluation map.
* `point_threshold`: if every nonzero point has at least `d` nonvanishing forms, then
  `prodIdeal L univ r = 𝔪 ^ r` for `r ≤ d`. If moreover some nonzero point has exactly `d`
  (a minimum-weight codeword), then equality fails at every `r > d`.
-/

namespace Nightfall.DistanceSaturation.PointThreshold

open MvPolynomial Finset

variable {K : Type*} [Field K] [DecidableEq K] {k n : ℕ}

/-- Number of forms not vanishing at `x`: the weight of the codeword of `x`. -/
noncomputable def weightAt (L : Fin n → Fin k → K) (x : Fin k → K) : ℕ :=
  (univ.filter fun i => eval x (form L i) ≠ 0).card

theorem eval_form (L : Fin n → Fin k → K) (x : Fin k → K) (i : Fin n) :
    eval x (form L i) = ∑ j, L i j * x j := by
  simp [form]

/-- If no nonzero point annihilates all forms indexed by `U`, they generate `𝔪`. -/
theorem maxIdeal_le_span_of_noCommonZero (L : Fin n → Fin k → K) (U : Finset (Fin n))
    (hU : ∀ x : Fin k → K, (∀ i ∈ U, eval x (form L i) = 0) → x = 0) :
    (maxIdeal : Ideal (MvPolynomial (Fin k) K)) ≤ Ideal.span (form L '' (U : Set (Fin n))) := by
  -- the evaluation map on the forms of `U`
  let f : (Fin k → K) →ₗ[K] (U → K) :=
    { toFun := fun x i => ∑ j, L i j * x j
      map_add' := fun x y => by funext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext i; simp [Finset.mul_sum, mul_left_comm] }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply hU x
    intro i hi
    rw [eval_form]
    exact congrFun hx ⟨i, hi⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hinj)
  -- coefficients of the left inverse
  have hcoord : ∀ x : Fin k → K, ∀ j, x j = ∑ i : U, g (Pi.single i 1) j * f x i := by
    intro x j
    have h1 : g (f x) = x := by
      have := congrArg (fun φ => φ x) hg
      simpa using this
    have h2 : f x = ∑ i : U, f x i • (Pi.single i 1 : U → K) := by
      funext i'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← h1, h2]
    simp [map_sum, map_smul, Finset.sum_apply, mul_comm]
  rw [maxIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  -- `X j` equals the polynomial combination of the forms
  have hpoly : (X j : MvPolynomial (Fin k) K) =
      ∑ i : U, C (g (Pi.single i 1) j) * form L i := by
    have hδ : ∀ j', (∑ i : U, g (Pi.single i 1) j * L i j') = if j' = j then 1 else 0 := by
      intro j'
      have := hcoord (Pi.single j' 1) j
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      rw [← this]
      exact if_congr eq_comm rfl rfl
    calc (X j : MvPolynomial (Fin k) K)
        = ∑ j', C (if j' = j then (1 : K) else 0) * X j' := by
          simp [Finset.sum_ite_eq']
      _ = ∑ j', C (∑ i : U, g (Pi.single i 1) j * L i j') * X j' := by
          simp_rw [hδ]
      _ = ∑ i : U, C (g (Pi.single i 1) j) * form L i := by
          simp only [form, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
  rw [SetLike.mem_coe, hpoly]
  refine Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, i.2, rfl⟩))

/-- **Point threshold = minimum distance** (umbrella §F1), both directions. -/
theorem point_threshold (L : Fin n → Fin k → K) (d : ℕ)
    (hdist : ∀ x : Fin k → K, x ≠ 0 → d ≤ weightAt L x) :
    (∀ r, r ≤ d → prodIdeal L univ r = (maxIdeal : Ideal (MvPolynomial (Fin k) K)) ^ r) ∧
    ((∃ x : Fin k → K, x ≠ 0 ∧ weightAt L x = d) →
      ∀ r, d < r → prodIdeal L univ r ≠ (maxIdeal : Ideal (MvPolynomial (Fin k) K)) ^ r) := by
  refine ⟨fun r hr => prodIdeal_eq_pow L r univ ?_, ?_⟩
  · intro U _ hcard
    apply maxIdeal_le_span_of_noCommonZero L U
    intro x hx
    by_contra hne
    have hw := hdist x hne
    have hsub : (univ.filter fun i => eval x (form L i) ≠ 0) ⊆ univ \ U := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact fun hiU => hi (hx i hiU)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ_diff, Fintype.card_fin] at h1
    unfold weightAt at hw
    simp only [Fintype.card_fin, Finset.card_univ] at hcard
    have hUc : U.card ≤ n := by simpa using Finset.card_le_univ U
    omega
  · rintro ⟨x, hx, hxw⟩ r hr
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx (funext h)
    apply prodIdeal_ne_pow_of_lowWeight L r x j hj
    unfold weightAt at hxw
    omega

end Nightfall.DistanceSaturation.PointThreshold
