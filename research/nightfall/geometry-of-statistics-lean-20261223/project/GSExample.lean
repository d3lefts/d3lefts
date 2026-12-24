import GSReached

/-! Example 7.7: the hypothesis `Reached` cannot be dropped. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

/-- The phase `(-1)^(x₀x₁)`. -/
noncomputable def czPhase (x : Word (Fin 2)) : ℂ := if x 0 * x 1 = 0 then 1 else -1

noncomputable def cz (a b : ZMod 2) : ℂ := if a * b = 0 then 1 else -1

theorem cz_flip {a a' : ZMod 2} (h : a ≠ a') (b : ZMod 2) :
    cz a (b + 1) * cz a' (b + 1) = -(cz a b * cz a' b) := by
  have h11 : (1 + 1 : ZMod 2) = 0 := z2_add_self 1
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases a' with rfl | rfl <;>
    rcases z2_cases b with rfl | rfl
  all_goals first
    | exact absurd rfl h
    | simp [cz, h11]

theorem star_czPhase (x : Word (Fin 2)) : star (czPhase x) = czPhase x := by
  unfold czPhase
  split_ifs <;> simp

theorem norm_czPhase (x : Word (Fin 2)) : ‖czPhase x‖ = 1 := by
  unfold czPhase
  split_ifs <;> simp

theorem czState : ∃ c : ℂ, ∀ x y : Word (Fin 2),
    phaseMemory (⊤ : Code (Fin 2)) czPhase x y = c * (czPhase x * czPhase y) := by
  refine ⟨((Real.sqrt (2 ^ Module.finrank (ZMod 2) (⊤ : Code (Fin 2))) : ℝ) : ℂ)⁻¹ *
    star (((Real.sqrt (2 ^ Module.finrank (ZMod 2) (⊤ : Code (Fin 2))) : ℝ) : ℂ)⁻¹),
    fun x y => ?_⟩
  simp only [phaseMemory, phaseAmplitude, Submodule.mem_top, if_true, star_mul', star_czPhase]
  ring

theorem cz_agree (i j : Fin 2) (hij : i ≠ j) (hall : ∀ k, k = i ∨ k = j)
    (hz : ∀ x : Word (Fin 2), czPhase x = cz (x i) (x j)) {A : Finset (Fin 2)}
    (hA : j ∉ A) : marginal A (phaseMemory (⊤ : Code (Fin 2)) czPhase) =
      marginal A (diagPart (phaseMemory (⊤ : Code (Fin 2)) czPhase)) := by
  classical
  obtain ⟨c, hc⟩ := czState
  set ρ := phaseMemory (⊤ : Code (Fin 2)) czPhase with hρ
  ext p q
  rw [← sub_eq_zero]
  let F : Word (Fin 2) → Word (Fin 2) → ℂ := fun x y =>
    if restrictWord A x = p ∧ restrictWord A y = q ∧ outsideEq A x y
      then ρ x y - diagPart ρ x y else 0
  have hS : marginal A ρ p q - marginal A (diagPart ρ) p q = ∑ x, ∑ y, F x y := by
    unfold marginal
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : restrictWord A x = p ∧ restrictWord A y = q ∧ outsideEq A x y
    · simp only [F, if_pos h]
    · simp only [F, if_neg h, sub_zero]
  have hres : ∀ x : Word (Fin 2), restrictWord A (x + unitWord j) = restrictWord A x := by
    intro x
    funext k
    show x k + unitWord j k = x k
    rw [unitWord_ne (i := (k : Fin 2)) (j := j) (fun h => hA (h ▸ k.2)), add_zero]
  have hflip : ∀ x y, F (x + unitWord j) (y + unitWord j) = -F x y := by
    intro x y
    have hout : outsideEq A (x + unitWord j) (y + unitWord j) ↔ outsideEq A x y := by
      simp only [outsideEq, Pi.add_apply, add_left_inj]
    simp only [F, hres, hout]
    by_cases h : restrictWord A x = p ∧ restrictWord A y = q ∧ outsideEq A x y
    · rw [if_pos h, if_pos h]
      by_cases hxy : x = y
      · subst hxy
        simp [diagPart]
      · have hxy' : x + unitWord j ≠ y + unitWord j := fun h => hxy (add_right_cancel h)
        have hj : x j = y j := h.2.2 j hA
        have hi : x i ≠ y i := by
          intro hi
          apply hxy
          funext k
          rcases hall k with rfl | rfl
          · exact hi
          · exact hj
        simp only [diagPart, if_neg hxy, if_neg hxy', sub_zero]
        rw [hc, hc, hz, hz, hz, hz]
        simp only [Pi.add_apply]
        rw [unitWord_ne hij, unitWord_self, add_zero, add_zero, ← hj, cz_flip hi]
        ring
    · rw [if_neg h, if_neg h, neg_zero]
  have hneg : ∑ x, ∑ y, F x y = -∑ x, ∑ y, F x y := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (unitWord j))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (unitWord j)), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => hflip x y
  rw [hS]
  exact self_eq_neg.mp hneg

theorem uda_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Op ι} {j k : ℕ} (h : j ≤ k)
    (hj : UDA j M) : UDA k M :=
  ⟨hj.1, fun N hN hag => hj.2 N hN fun A hA => hag A (hA.trans h)⟩

theorem hypothesisNeeded : claimHypothesisNeeded := by
  have htop : (⊤ : Code (Fin 2)) ≠ ⊥ := by
    intro h
    have h1 : (unitWord 0 : Word (Fin 2)) ∈ (⊥ : Code (Fin 2)) := h ▸ Submodule.mem_top
    have h2 := congrFun ((Submodule.mem_bot (ZMod 2)).mp h1) 0
    rw [unitWord_self] at h2
    exact z2_one_ne h2
  have hσ : spanWeight (⊤ : Code (Fin 2)) = 1 := by
    refine le_antisymm (Nat.sInf_le (eq_top_iff.mpr fun x _ => ?_)) (spanWeight_pos htop)
    have hx : x = ∑ i, x i • unitWord i := by
      funext k
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · rw [unitWord_self, mul_one]
      · intro i _ hi
        rw [unitWord_ne (Ne.symm hi), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ k) h
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Submodule.mem_top, ?_⟩)
    refine (wt_le_card {i} fun k hk => ?_).trans (by simp)
    exact unitWord_ne fun h => hk (Finset.mem_singleton.mpr h)
  refine ⟨hσ, ?_, ?_, ?_⟩
  · refine Nat.le_zero.mp (Nat.sInf_le (le_antisymm
      (Submodule.span_le.mpr fun v hv => hv.1) fun v hv => ?_))
    have h0 : v = 0 := by
      funext i
      have h := hv (unitWord i) Submodule.mem_top
      rw [← sum_unitWord i v, Finset.sum_congr rfl fun k _ => mul_comm (unitWord i k) (v k), h]
      rfl
    rw [h0]
    exact Submodule.zero_mem _
  · intro hR
    apply htop
    rw [eq_bot_iff]
    conv_lhs => rw [← show Submodule.span (ZMod 2) {g | g ∈ (⊤ : Code (Fin 2)) ∧
      wt g ≤ spanWeight (⊤ : Code (Fin 2)) ∧ Meets (⊤ : Code (Fin 2)) g} = ⊤ from hR]
    refine Submodule.span_le.mpr fun g hg => ?_
    exfalso
    have hne : ∀ i, g i ≠ 0 := by
      intro i
      obtain ⟨k, hk, hk'⟩ := hg.2.2 (unitWord i) Submodule.mem_top (fun h => z2_one_ne (by
        have h1 := congrFun h i
        rwa [unitWord_self] at h1))
      by_cases h : k = i
      · exact h ▸ hk
      · exact absurd (unitWord_ne h) hk'
    have h2 := two_le_wt (x := g) (i := 0) (j := 1) (by decide) (hne 0) (hne 1)
    have h3 := hg.2.1
    omega
  · have hu : ∀ c ∈ (⊤ : Code (Fin 2)), ‖czPhase c‖ = 1 := fun c _ => norm_czPhase c
    have hd := density_phaseMemory (⊤ : Code (Fin 2)) czPhase hu
    show detOrder (phaseMemory (⊤ : Code (Fin 2)) czPhase) = 2
    refine le_antisymm (Nat.sInf_le ?_) ?_
    · have h := uda_card hd
      rwa [Fintype.card_fin] at h
    by_contra hlt
    rw [not_le] at hlt
    have h1 : UDA 1 (phaseMemory (⊤ : Code (Fin 2)) czPhase) :=
      uda_mono (by omega) (detOrder_spec (⊤ : Code (Fin 2)) czPhase hu)
    have hdiag : density (diagPart (phaseMemory (⊤ : Code (Fin 2)) czPhase)) := by
      refine ⟨psd_diagPart_rankOne _, ?_⟩
      have h := hd.2
      simpa [diagPart] using h
    have hag : marginalAgreement 1 (phaseMemory (⊤ : Code (Fin 2)) czPhase)
        (diagPart (phaseMemory (⊤ : Code (Fin 2)) czPhase)) := by
      intro A hA
      by_cases h : (1 : Fin 2) ∈ A
      · have h0 : (0 : Fin 2) ∉ A := by
          intro h0
          exact absurd (Finset.card_le_one.mp hA 0 h0 1 h) (by decide)
        refine cz_agree 1 0 (by decide) (fun k => ?_) (fun x => ?_) h0
        · fin_cases k <;> simp
        · show (if x 0 * x 1 = 0 then (1 : ℂ) else -1) = if x 1 * x 0 = 0 then 1 else -1
          rw [mul_comm]
      · refine cz_agree 0 1 (by decide) (fun k => ?_) (fun x => rfl) h
        fin_cases k <;> simp
    have heq := h1.2 _ hdiag hag
    have hentry := congrFun (congrFun heq 0) (unitWord 0)
    have hne : (0 : Word (Fin 2)) ≠ unitWord 0 := by
      intro h
      have h2 := congrFun h 0
      rw [unitWord_self] at h2
      exact z2_one_ne h2.symm
    simp only [diagPart, if_neg hne] at hentry
    exact mul_ne_zero (phaseAmplitude_ne_zero _ czPhase hu Submodule.mem_top)
      (star_ne_zero.mpr (phaseAmplitude_ne_zero _ czPhase hu Submodule.mem_top)) hentry.symm

end Nightfall.GeometryOfStatistics
