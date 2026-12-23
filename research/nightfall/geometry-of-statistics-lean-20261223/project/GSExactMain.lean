import GSExplicit
import GSTwist
import GSPointThreshold
import TensorMain

/-! Theorems 3.8 and 7.10, Remark 7.8, Proposition 7.9, Theorem 8.1 on reached codes,
Corollary 8.2 and Proposition 9.3. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Lemmas
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- On the `[3,2,2]` pattern every phase is local. -/
theorem Pattern.solves {C : Code ι} {a b e : ι} (h : Pattern C a b e) : SolvesPhases C := by
  classical
  intro φ
  let p := φ (unitWord a + unitWord b) - φ 0
  let q := φ (unitWord a + unitWord e) - φ 0
  let s := φ (unitWord b + unitWord e) - φ 0
  have hab := h.pair_mem
  have hae := h.swap_be.pair_mem
  have hbe := h.swap_ab.swap_be.pair_mem
  let θ : ι → ℝ := fun i => if i = a then (p + q - s) / 2 else
    if i = b then (p + s - q) / 2 else if i = e then (q + s - p) / 2 else 0
  have ta : θ a = (p + q - s) / 2 := if_pos rfl
  have tb : θ b = (p + s - q) / 2 := by
    show (if b = a then _ else if b = b then _ else _) = _
    rw [if_neg h.ab.symm, if_pos rfl]
  have te : θ e = (q + s - p) / 2 := by
    show (if e = a then _ else if e = b then _ else if e = e then _ else _) = _
    rw [if_neg h.ae.symm, if_neg h.be.symm, if_pos rfl]
  refine ⟨φ 0, θ, fun c hc => ?_⟩
  have hsum : ∑ i, realWord c i * θ i =
      realWord c a * θ a + (realWord c b * θ b + realWord c e * θ e) := by
    rw [← Finset.sum_subset (Finset.subset_univ {a, b, e})]
    · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · simpa using h.be
      · simpa using ⟨h.ab, h.ae⟩
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have : c i = 0 := ((h.mem c).mp hc).2 i hi.1 hi.2.1 hi.2.2
      simp [realWord, this]
  rw [hsum, ta, tb, te]
  have ce := h.third hc
  have ea : (unitWord a + unitWord b : Word ι) a = 1 := by
    rw [Pi.add_apply, unitWord_self, unitWord_ne h.ab, add_zero]
  have eb : (unitWord a + unitWord b : Word ι) b = 1 := by
    rw [Pi.add_apply, unitWord_self, unitWord_ne h.ab.symm, zero_add]
  have fa : (unitWord a + unitWord e : Word ι) a = 1 := by
    rw [Pi.add_apply, unitWord_self, unitWord_ne h.ae, add_zero]
  have fb : (unitWord a + unitWord e : Word ι) b = 0 := by
    rw [Pi.add_apply, unitWord_ne h.ab.symm, unitWord_ne h.be, add_zero]
  have ga : (unitWord b + unitWord e : Word ι) a = 0 := by
    rw [Pi.add_apply, unitWord_ne h.ab, unitWord_ne h.ae, add_zero]
  have gb : (unitWord b + unitWord e : Word ι) b = 1 := by
    rw [Pi.add_apply, unitWord_self, unitWord_ne h.be, add_zero]
  rcases z2_cases (c a) with ha | ha <;> rcases z2_cases (c b) with hb | hb
  · have hc0 : c = 0 := h.ext hc C.zero_mem ha hb
    rw [hc0]
    simp [realWord]
  · have he : c e = 1 := by rw [ce, ha, hb, zero_add]
    have hcw : c = unitWord b + unitWord e :=
      h.ext hc hbe (ha.trans ga.symm) (hb.trans gb.symm)
    have r1 : realWord c a = 0 := by simp [realWord, ha]
    have r2 : realWord c b = 1 := by simp [realWord, hb]
    have r3 : realWord c e = 1 := by simp [realWord, he]
    have hs : φ c = s + φ 0 := by rw [hcw]; simp [s]
    rw [r1, r2, r3, hs]
    ring
  · have he : c e = 1 := by rw [ce, ha, hb, add_zero]
    have hcw : c = unitWord a + unitWord e :=
      h.ext hc hae (ha.trans fa.symm) (hb.trans fb.symm)
    have r1 : realWord c a = 1 := by simp [realWord, ha]
    have r2 : realWord c b = 0 := by simp [realWord, hb]
    have r3 : realWord c e = 1 := by simp [realWord, he]
    have hs : φ c = q + φ 0 := by rw [hcw]; simp [q]
    rw [r1, r2, r3, hs]
    ring
  · have he : c e = 0 := by rw [ce, ha, hb, z2_add_self]
    have hcw : c = unitWord a + unitWord b :=
      h.ext hc hab (ha.trans ea.symm) (hb.trans eb.symm)
    have r1 : realWord c a = 1 := by simp [realWord, ha]
    have r2 : realWord c b = 1 := by simp [realWord, hb]
    have r3 : realWord c e = 0 := by simp [realWord, he]
    have hs : φ c = p + φ 0 := by rw [hcw]; simp [p]
    rw [r1, r2, r3, hs]
    ring

/-- A meeting word has weight at least the dimension. -/
theorem finrank_le_wt {C : Code ι} {g : Word ι} (hg : Meets C g) :
    Module.finrank (ZMod 2) C ≤ wt g := by
  let R : C →ₗ[ZMod 2] (diffSites g 0 → ZMod 2) :=
    { toFun := fun x => restrictWord (diffSites g 0) (x : Word ι)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hR : Function.Injective R := fun x y hxy =>
    Subtype.ext (injOn_of_meets hg x.2 y.2 hxy)
  have h := LinearMap.finrank_le_finrank_of_injective hR
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  exact h

theorem finrank_le_minDist {C : Code ι} (hC : C ≠ ⊥) (hI : Intersecting C) :
    Module.finrank (ZMod 2) C ≤ minDist C := by
  obtain ⟨c, hc, hc0, hw⟩ := exists_minWord hC
  rw [← hw]
  exact finrank_le_wt (hI c hc hc0)

theorem exact_order {C : Code ι} (hC : C ≠ ⊥) (hR : Reached C) (h : ¬ Carries322 C)
    {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) :
    detOrder (phaseMemory C ζ) = spanWeight C := by
  refine le_antisymm ?_ (span_le_detOrder C ζ hζ)
  have h1 := uda_reached hC hR ζ hζ
  rw [max_eq_right (dual_le_of_not_carries hC hR h)] at h1
  exact Nat.sInf_le h1

theorem carries_order {C : Code ι} (hR : Reached C) (h : Carries322 C)
    {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) :
    detOrder (phaseMemory C ζ) = 3 := by
  obtain ⟨a, b, e, hp⟩ := exists_pattern_of_carries hR h
  obtain ⟨θ, t, hθ, ht, hloc⟩ := local_of_solves hp.solves hζ
  rw [local_order C hθ ht hloc, hp.spanWeight_eq, hp.dualOrder_eq]
  rfl

/-- Spanned by minimum words iff `σ = d`. -/
theorem spanWeight_eq_minDist_iff {C : Code ι} (hC : C ≠ ⊥) :
    spanWeight C = minDist C ↔ Submodule.span (ZMod 2) {c | IsMinWord C c} = C := by
  constructor
  · intro h
    refine le_antisymm (Submodule.span_le.mpr fun c hc => hc.1) ?_
    conv_lhs => rw [← low_spanWeight C]
    refine Submodule.span_le.mpr fun c hc => ?_
    by_cases h0 : c = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span
        ⟨hc.1, h0, le_antisymm (h ▸ hc.2) (minDist_le hc.1 h0)⟩
  · intro h
    refine le_antisymm (Nat.sInf_le ?_) (minDist_le_spanWeight hC)
    refine le_antisymm (Submodule.span_le.mpr fun c hc => hc.1) ?_
    conv_lhs => rw [← h]
    exact Submodule.span_mono fun c hc => ⟨hc.1, hc.2.2.le⟩

theorem reached_tensor {C₁ : Code ι} {C₂ : Code κ} (h1 : C₁ ≠ ⊥) (h2 : C₂ ≠ ⊥)
    (r1 : Reached C₁) (r2 : Reached C₂) : Reached (tensorCode C₁ C₂) := by
  have hσ : spanWeight C₁ * spanWeight C₂ = spanWeight (tensorCode C₁ C₂) :=
    le_antisymm (le_spanWeight_tensor h1 h2) (spanWeight_tensor_le C₁ C₂)
  have hmeet : ∀ {g₁ : Word ι} {g₂ : Word κ}, Meets C₁ g₁ → Meets C₂ g₂ →
      Meets (tensorCode C₁ C₂) (prodWord g₁ g₂) := by
    intro g₁ g₂ m1 m2 M hM hM0
    obtain ⟨⟨i₀, j₀⟩, h₀⟩ := Function.ne_iff.mp hM0
    obtain ⟨i, hi, hi'⟩ := m1 (col M j₀) (col_mem hM j₀) (fun h => h₀ (congrFun h i₀))
    obtain ⟨j, hj, hj'⟩ := m2 (row M i) (row_mem hM i) (fun h => hi' (congrFun h j₀))
    exact ⟨(i, j), mul_ne_zero hi hj, hj'⟩
  refine le_antisymm (Submodule.span_le.mpr fun g hg => hg.1) (Submodule.span_le.mpr ?_)
  rintro _ ⟨u, hu, v, hv, rfl⟩
  let T : Code (ι × κ) := Submodule.span (ZMod 2) {g | g ∈ tensorCode C₁ C₂ ∧
    wt g ≤ spanWeight (tensorCode C₁ C₂) ∧ Meets (tensorCode C₁ C₂) g}
  have step1 : ∀ v', v' ∈ C₂ ∧ wt v' ≤ spanWeight C₂ ∧ Meets C₂ v' → ∀ u' ∈ C₁,
      prodWord u' v' ∈ T := by
    intro v' hv' u' hu'
    have hle : Submodule.span (ZMod 2) {g | g ∈ C₁ ∧ wt g ≤ spanWeight C₁ ∧ Meets C₁ g} ≤
        T.comap ((prodL (ι := ι) (κ := κ)).flip v') :=
      Submodule.span_le.mpr fun a ha => Submodule.subset_span
        ⟨prodWord_mem ha.1 hv'.1,
          ((wt_prodWord a v').le.trans (Nat.mul_le_mul ha.2.1 hv'.2.1)).trans hσ.le,
          hmeet ha.2.2 hv'.2.2⟩
    rw [show Submodule.span (ZMod 2) {g | g ∈ C₁ ∧ wt g ≤ spanWeight C₁ ∧ Meets C₁ g} = C₁
      from r1] at hle
    exact hle hu'
  have hle : Submodule.span (ZMod 2) {g | g ∈ C₂ ∧ wt g ≤ spanWeight C₂ ∧ Meets C₂ g} ≤
      T.comap (prodL (ι := ι) (κ := κ) u) :=
    Submodule.span_le.mpr fun b hb => step1 b hb u hu
  rw [show Submodule.span (ZMod 2) {g | g ∈ C₂ ∧ wt g ≤ spanWeight C₂ ∧ Meets C₂ g} = C₂
    from r2] at hle
  exact hle hv

end Lemmas

theorem dualNeverBinds : claimDualNeverBinds := by
  intro ι _ _ C hC hR
  refine ⟨dual_le_of_not_carries hC hR, fun h => ?_⟩
  obtain ⟨a, b, e, hp⟩ := exists_pattern_of_carries hR h
  exact ⟨hp.spanWeight_eq, hp.dualOrder_eq⟩

theorem constantPhase : claimConstantPhase := by
  intro ι _ _ C
  refine ⟨constant_order C, fun u => ?_⟩
  refine local_order C (t := fun i => if u i = 0 then 1 else -1) norm_one (fun i => ?_)
    fun c _ => signChar_local u c
  show ‖(if u i = 0 then (1 : ℂ) else -1)‖ = 1
  split_ifs <;> simp

theorem rigidity : claimRigidity := by
  intro ι _ _ C hC ζ hζ
  obtain ⟨θ, t, hθ, ht, hloc⟩ := local_of_solves (solves_of_affineIndependent hC) hζ
  exact ⟨⟨θ, t, hθ, ht, hloc⟩, local_order C hθ ht hloc⟩

theorem exactLaw : claimExactLaw := by
  intro ι _ _ C hC hR ζ hζ
  refine ⟨fun h => exact_order hC hR h hζ, fun h => carries_order hR h hζ, fun hI => ?_⟩
  exact (finrank_le_minDist hC hI).trans
    ((minDist_le_spanWeight hC).trans (span_le_detOrder C ζ hζ))

theorem criterionReached : claimCriterionReached := by
  intro ι _ _ C hC hR
  have hw := (worstPhase ι C hC hR).1
  have hd := minDist_le_spanWeight hC
  have hu := uniform_reached hC hR
  have key : max (dualOrder C) (spanWeight C) = minDist C ↔
      (spanWeight C = minDist C ∧ dualOrder C ≤ minDist C) := by omega
  refine ⟨⟨fun h => ?_, fun h ζ hζ => ?_⟩, by rw [hw]; exact key⟩
  · exact key.mp (hu.symm.trans (h _ fun _ _ => norm_one))
  · rw [everyPhase ι C hC hR (h.1.symm ▸ h.2) ζ hζ, h.1]

theorem certThreshold {ι : Type} [Fintype ι] [DecidableEq ι] {C : Code ι} (hC : C ≠ ⊥)
    {r : ℕ} (b : Module.Basis (Fin r) (ZMod 2) C) :
    IsCertThreshold (fun j => (b j : Word ι)) (minDist C) := by
  classical
  let G : Fin r → ι → ZMod 2 := fun j => (b j : Word ι)
  have hword : ∀ x : Fin r → ZMod 2,
      Nightfall.Flagship.codeword G x = ((∑ j, x j • b j : C) : Word ι) := by
    intro x
    funext i
    rw [Submodule.coe_sum, Finset.sum_apply]
    show ∑ j, G j i * x j = _
    refine Finset.sum_congr rfl fun j _ => ?_
    show G j i * x j = x j * (b j : Word ι) i
    exact mul_comm _ _
  have hwt : ∀ x : Fin r → ZMod 2, Nightfall.Flagship.wt G Finset.univ x =
      wt ((∑ j, x j • b j : C) : Word ι) := by
    intro x
    rw [← hword x]
    unfold Nightfall.Flagship.wt
    refine congrArg Finset.card ?_
    ext i
    rw [mem_supp, @Finset.mem_filter _ _ (_) _ _]
    simp
  have hiff : ∀ a, (∀ x : Fin r → ZMod 2, x ≠ 0 →
      a ≤ Nightfall.Flagship.wt G Finset.univ x) ↔ a ≤ minDist C := by
    intro a
    constructor
    · intro h
      obtain ⟨c, hc, hc0, hw⟩ := exists_minWord hC
      have hx := b.sum_repr ⟨c, hc⟩
      have h1 := h (fun j => b.repr ⟨c, hc⟩ j) (by
        intro h0
        apply hc0
        have h2 : (0 : C) = ⟨c, hc⟩ := by
          rw [← hx]
          refine (Finset.sum_eq_zero fun j _ => ?_).symm
          have h3 : b.repr ⟨c, hc⟩ j = 0 := congrFun h0 j
          rw [h3, zero_smul]
        exact (congrArg Subtype.val h2).symm)
      rw [hwt, hx, hw] at h1
      exact h1
    · intro h x hx
      rw [hwt]
      refine h.trans (minDist_le (Subtype.property _) fun h0 => hx ?_)
      have h1 : (∑ j, x j • b j : C) = 0 := Subtype.ext h0
      funext j
      exact Fintype.linearIndependent_iff.mp b.linearIndependent x h1 j
  refine ⟨fun a _ ha => (Nightfall.Flagship.foldIdeal_eq_pow_iff G a).mpr
    ((hiff a).mpr ha), fun s hs => ?_⟩
  by_cases h0 : s = 0
  · omega
  · exact (hiff s).mp ((Nightfall.Flagship.foldIdeal_eq_pow_iff G s).mp
      (hs s (by omega) le_rfl))

theorem certificates : claimCertificates := by
  intro ι _ _ C hC hR r b
  have ht := certThreshold hC b
  refine ⟨ht, fun t ht' => ?_⟩
  have e : t = minDist C := ht'.unique ht
  subst e
  refine ⟨fun h => ⟨⟨fun hall => ?_, fun hs ζ hζ => ?_⟩, spanWeight_eq_minDist_iff hC⟩,
    fun h => ?_⟩
  · rw [← hall (fun _ => 1) fun _ _ => norm_one]
    exact (exact_order hC hR h fun _ _ => norm_one).symm
  · rw [exact_order hC hR h hζ, hs]
  · have h2 := (dualNeverBinds ι C hC hR).2 h
    have hd : minDist C = 2 := by
      obtain ⟨a, b', e, hp⟩ := exists_pattern_of_carries hR h
      refine le_antisymm (h2.1 ▸ minDist_le_spanWeight hC) ?_
      obtain ⟨c, hc, hc0, hw⟩ := exists_minWord hC
      rw [← hw]
      have hs := hp.third hc
      rcases z2_cases (c a) with ha | ha <;> rcases z2_cases (c b') with hb | hb
      · exact absurd (hp.ext hc C.zero_mem ha hb) hc0
      · rw [ha, hb, zero_add] at hs
        exact two_le_wt hp.be (hb ▸ z2_one_ne) (hs ▸ z2_one_ne)
      · rw [ha, hb, add_zero] at hs
        exact two_le_wt hp.ae (ha ▸ z2_one_ne) (hs ▸ z2_one_ne)
      · exact two_le_wt hp.ab (ha ▸ z2_one_ne) (hb ▸ z2_one_ne)
    refine ⟨hd, fun ζ hζ hU => ?_⟩
    have h3 : detOrder (phaseMemory C ζ) ≤ minDist C := Nat.sInf_le hU
    rw [carries_order hR h hζ, hd] at h3
    omega

theorem tensorReached : claimTensorReached := by
  intro ι κ _ _ _ _ C₁ C₂ h1 h2 r1 r2
  have hR := reached_tensor h1 h2 r1 r2
  refine ⟨hR, fun h ζ hζ => ?_⟩
  rw [exact_order (tensorCode_ne_bot h1 h2) hR h hζ]
  exact le_antisymm (spanWeight_tensor_le C₁ C₂) (le_spanWeight_tensor h1 h2)

end Nightfall.GeometryOfStatistics
