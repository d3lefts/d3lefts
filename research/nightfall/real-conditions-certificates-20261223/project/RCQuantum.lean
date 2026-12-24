import RCExt
import SWMain
import Nightfall.Flagship.PointThreshold

/-! # Coset blindness, determination orders and the certificate threshold

States, marginals and the determination order are those of the determination-order development
(`GBCFiniteCore`, `GBCModel`, `DSStatements`, `SWStatements`, copied unchanged). -/

open MvPolynomial Nightfall.Composition Nightfall.GBC Nightfall.DistanceSaturation
  Nightfall.SpanWeight

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

section Point

variable {K : Type} [Field K] [DecidableEq K] [Infinite K] {σ ι : Type} [Fintype σ]
  [DecidableEq σ] [Fintype ι] [DecidableEq ι]

theorem idealOf_bot : idealOf (⊥ : Submodule K (σ → K)) = Calculus.originIdeal σ K := by
  apply le_antisymm
  · rw [idealOf_eq_span, Ideal.span_le]
    rintro _ ⟨lam, _, rfl⟩
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine (mem_idealOf _ _).mpr fun w hw => ?_
    rw [Submodule.mem_bot] at hw
    rw [hw, eval_X]
    rfl

/-- At a point the threshold is the minimum distance. -/
theorem tau_bot (Φ : (σ → K) →ₗ[K] (ι → K)) (h : (⊥ : Submodule K (σ → K)) ≠ ⊤) :
    tau Φ ⊥ = dRel Φ ⊥ := by
  rw [tau_eq_dRel_iff Φ h]
  intro s hs
  let G : σ → ι → K := fun j i => Φ (Pi.single j 1) i
  have hcw : ∀ x, Flagship.codeword G x = Φ x := by
    intro x
    funext i
    conv_rhs => rw [vec_expand x, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hwt : ∀ x, Flagship.wt G Finset.univ x = weight (Φ x) := by
    intro x
    unfold Flagship.wt weight
    rw [hcw]
  have hmain := (Flagship.obstruction_point_eq_pow_iff G s).mpr fun x hx => by
    rw [hwt]
    exact hs.trans (dRel_le fun hb => hx ((Submodule.mem_bot K).mp hb))
  rw [idealOf_bot, ← hmain]
  unfold certIdeal
  rw [Submodule.bot_coe]
  rfl

end Point

section Binary

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- The code `C = Φ(F_2^σ)`. -/
abbrev binCode (Φ : (σ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) : Code ι := LinearMap.range Φ

theorem weight_eq_wt (z : Word ι) : weight z = wt z := by
  unfold weight wt diffSites
  congr

/-- `d_rel(W)` is the relative distance of `Φ(W)` in `C`. -/
theorem dRel_eq_relDist {Φ : (σ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)} (hΦ : Function.Injective Φ)
    (W : Submodule (ZMod 2) (σ → ZMod 2)) : dRel Φ W = relDist (binCode Φ) (W.map Φ) := by
  unfold dRel relDist
  congr 1
  ext w
  constructor
  · rintro ⟨x, hx, hw⟩
    refine ⟨Φ x, ⟨x, rfl⟩, ?_, by rw [← weight_eq_wt, hw]⟩
    rintro ⟨y, hy, hyx⟩
    exact hx (hΦ hyx ▸ hy)
  · rintro ⟨_, ⟨x, rfl⟩, hx, hw⟩
    exact ⟨x, fun h => hx ⟨x, h, rfl⟩, by rw [weight_eq_wt, hw]⟩

theorem map_lt_binCode {Φ : (σ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)} (hΦ : Function.Injective Φ)
    {W : Submodule (ZMod 2) (σ → ZMod 2)} (hW : W ≠ ⊤) : W.map Φ < binCode Φ := by
  obtain ⟨x, hx, _⟩ := exists_dRel Φ hW
  refine lt_of_le_of_ne ?_ fun h => ?_
  · rintro _ ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  · have hm : Φ x ∈ W.map Φ := by
      rw [h]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hm
    exact hx (hΦ hyx ▸ hy)

/-- Dephasing across the cosets of `U`. -/
noncomputable def cosetDephase (U : Code ι) (M : Op ι) : Op ι := by
  classical
  exact fun x y => if x - y ∈ U then M x y else 0

theorem cosetDephase_supported {C U : Code ι} {M : Op ι}
    (hM : codeSupported (C : Set (Word ι)) M) :
    codeSupported (C : Set (Word ι)) (cosetDephase U M) := by
  intro x y h
  unfold cosetDephase
  split_ifs
  · exact hM x y h
  · rfl

/-- **Coset blindness.** Marginals on fewer than `d_rel` sites do not see coherence between
cosets. -/
theorem marginal_cosetDephase (C U : Code ι) (M : Op ι)
    (hM : codeSupported (C : Set (Word ι)) M) (A : Finset ι)
    (hA : ∀ c ∈ C, c ∉ U → A.card < wt c) : marginal A (cosetDephase U M) = marginal A M := by
  ext u v
  unfold marginal
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : restrictWord A x = u ∧ restrictWord A y = v ∧ outsideEq A x y
  · rw [if_pos h, if_pos h]
    unfold cosetDephase
    by_cases hU : x - y ∈ U
    · rw [if_pos hU]
    · rw [if_neg hU]
      symm
      by_contra hne
      have hx : x ∈ C := by
        by_contra hx
        exact hne (hM x y (Or.inl hx))
      have hy : y ∈ C := by
        by_contra hy
        exact hne (hM x y (Or.inr hy))
      have h1 := hA _ (C.sub_mem hx hy) hU
      have h2 := Finset.card_le_card (outsideEq_diffSites_subset A x y h.2.2)
      rw [diffSites_eq_supp_sub] at h2
      exact absurd h1 (not_lt.mpr h2)
  · rw [if_neg h, if_neg h]

/-- At the relative distance a two-codeword state shows the coherence. -/
theorem exists_visible (C U : Code ι) {g : Word ι} (hg : g ∈ C) (hgU : g ∉ U) :
    ∃ M : Op ι, density M ∧ codeSupported (C : Set (Word ι)) M ∧
      marginal (diffSites g 0) (cosetDephase U M) ≠ marginal (diffSites g 0) M := by
  let E : Code ι := Submodule.span (ZMod 2) {g}
  have hgE : g ∈ E := Submodule.mem_span_singleton_self g
  have hEC : E ≤ C := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg)
  have hone : ∀ c ∈ E, ‖(fun _ => 1 : Word ι → ℂ) c‖ = 1 := fun _ _ => norm_one
  let M := phaseMemory E fun _ => 1
  have hME : codeSupported (E : Set (Word ι)) M := by
    rintro x y (h | h)
    · show phaseAmplitude E _ x * _ = 0
      rw [phaseAmplitude_off E _ h, zero_mul]
    · show _ * star (phaseAmplitude E _ y) = 0
      rw [phaseAmplitude_off E _ h, star_zero, mul_zero]
  have hinj : Set.InjOn (restrictWord (diffSites g 0)) (E : Set (Word ι)) := by
    intro x hx y hy hxy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    funext i
    by_cases hi : g i = 0
    · rw [Pi.smul_apply, Pi.smul_apply, hi, smul_zero, smul_zero]
    · exact congrFun hxy ⟨i, (mem_supp g i).mpr hi⟩
  have hout : outsideEq (diffSites g 0) 0 g := by
    intro i hi
    by_contra h
    exact hi ((mem_supp g i).mpr (Ne.symm h))
  refine ⟨M, density_phaseMemory E _ hone, fun x y h => hME x y ?_, fun h => ?_⟩
  · exact h.imp (fun hx hE => hx (hEC hE)) fun hy hE => hy (hEC hE)
  · have e1 := marginal_entry_of_injective_restriction (E : Set (Word ι)) M hME
      (diffSites g 0) hinj 0 g E.zero_mem hgE hout
    have e2 := marginal_entry_of_injective_restriction (E : Set (Word ι)) (cosetDephase U M)
      (cosetDephase_supported hME) (diffSites g 0) hinj 0 g E.zero_mem hgE hout
    rw [h, e1] at e2
    have h0 : cosetDephase U M 0 g = 0 := by
      unfold cosetDephase
      rw [if_neg]
      intro hU
      rw [zero_sub] at hU
      exact hgU (by simpa using U.neg_mem hU)
    rw [h0] at e2
    exact mul_ne_zero (phaseAmplitude_ne E _ hone E.zero_mem)
      (star_ne_zero.mpr (phaseAmplitude_ne E _ hone hgE)) e2

/-- **Theorem 4.5, quantum side.** Marginals on at most `k` sites miss the coset coherence of
every state on the code space exactly when `k < d_rel(W)`. -/
theorem blind_iff {Φ : (σ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)} (hΦ : Function.Injective Φ)
    {W : Submodule (ZMod 2) (σ → ZMod 2)} (hW : W ≠ ⊤) (k : ℕ) :
    (∀ M : Op ι, density M → codeSupported (binCode Φ : Set (Word ι)) M →
      ∀ A : Finset ι, A.card ≤ k → marginal A (cosetDephase (W.map Φ) M) = marginal A M) ↔
      k < dRel Φ W := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨x, hx, hw⟩ := exists_dRel Φ hW
    have hxU : Φ x ∉ W.map Φ := by
      rintro ⟨y, hy, hyx⟩
      exact hx (hΦ hyx ▸ hy)
    obtain ⟨M, hM, hMC, hne⟩ := exists_visible (binCode Φ) (W.map Φ) ⟨x, rfl⟩ hxU
    refine hne (h M hM hMC _ ?_)
    have : (diffSites (Φ x) 0).card = dRel Φ W := by
      rw [← hw, weight_eq_wt]
      rfl
    rw [this]
    exact not_lt.mp hlt
  · intro hk M _ hMC A hA
    refine marginal_cosetDephase _ _ M hMC A ?_
    rintro _ ⟨x, rfl⟩ hx
    have h1 := dRel_le (Φ := Φ) (W := W) (x := x) fun h => hx ⟨x, h, rfl⟩
    rw [weight_eq_wt] at h1
    omega

variable {K : Type} [Field K] [DecidableEq K] [Infinite K] [Algebra (ZMod 2) K]

/-- **Theorem 4.5, comparison.** -/
theorem tau_ext_le {Φ : (σ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)}
    {W : Submodule (ZMod 2) (σ → ZMod 2)} (hW : W ≠ ⊤) :
    tau (extCode K Φ) (extSpace K W) ≤ dRel Φ W ∧
      (tau (extCode K Φ) (extSpace K W) = dRel Φ W ↔ ∀ s ≤ dRel Φ W,
        certIdeal (extCode K Φ) (extSpace K W) s = idealOf (extSpace K W) ^ s) := by
  have hW' : extSpace K W ≠ ⊤ := extSpace_ne_top (K := K) hW
  have h1 := tau_le_dRel (extCode K Φ) hW'
  have h2 := tau_eq_dRel_iff (extCode K Φ) hW'
  rw [dRel_ext] at h1 h2
  exact ⟨h1, h2⟩

/-- **Theorem 4.7, the chain.** -/
theorem threshold_chain {Φ : (σ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)} (hΦ : Function.Injective Φ)
    {W : Submodule (ZMod 2) (σ → ZMod 2)} (hW : W ≠ ⊤) (ζ : Word ι → ℂ)
    (hζ : ∀ c ∈ binCode Φ, ‖ζ c‖ = 1) :
    tau (extCode K Φ) (extSpace K W) ≤ dRel Φ W ∧ dRel Φ W ≤ spanWeight (binCode Φ) ∧
      spanWeight (binCode Φ) ≤ detOrder (phaseMemory (binCode Φ) ζ) := by
  refine ⟨(tau_ext_le hW).1, ?_, (spanLower ι (binCode Φ) ζ hζ).1⟩
  rw [dRel_eq_relDist hΦ]
  exact relDist_le_spanWeight (map_lt_binCode hΦ hW)

/-- **Theorem 4.7, the point.** At `W = 0` the threshold is the minimum distance. -/
theorem threshold_point {Φ : (σ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)} (hΦ : Function.Injective Φ)
    (h0 : (⊥ : Submodule (ZMod 2) (σ → ZMod 2)) ≠ ⊤) :
    tau (extCode K Φ) (extSpace K (⊥ : Submodule (ZMod 2) (σ → ZMod 2))) = dRel Φ ⊥ ∧ dRel Φ ⊥ = minDist (binCode Φ) := by
  have hbot : extSpace K (⊥ : Submodule (ZMod 2) (σ → ZMod 2)) = ⊥ := by
    unfold extSpace
    refine Submodule.span_eq_bot.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx
    exact funext fun _ => map_zero _
  constructor
  · have hne : (⊥ : Submodule K (σ → K)) ≠ ⊤ := by
      rw [← hbot]
      exact extSpace_ne_top (K := K) h0
    rw [← dRel_ext (K := K) Φ ⊥, hbot]
    exact tau_bot _ hne
  · rw [dRel_eq_relDist hΦ, Submodule.map_bot]
    rfl

end Binary

end Nightfall.RealCond
