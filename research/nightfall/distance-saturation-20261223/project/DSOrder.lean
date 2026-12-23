import DSDetermination
import DSDual
import DSForm

/-! Theorem DS(b). The proof is direct: it does not cite the Clifford or Sandwich
theorems of *Branch to Find, Magic to Hide*. -/
namespace Nightfall.DistanceSaturation

open Nightfall.GBC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Separation by dual words -/

theorem exists_dual_sep (C : Code ι) {x : Word ι} (hx : x ∉ C) :
    ∃ u ∈ dualCode C, ∑ i, u i * x i ≠ 0 := by
  have hq : C.mkQ x ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero C).mp h)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ZMod 2) (Word ι ⧸ C), f (C.mkQ x) ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hq ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) (C.mkQ x)).mp hall)
  let F : Word ι →ₗ[ZMod 2] ZMod 2 := f.comp C.mkQ
  have hF : ∀ y : Word ι, ∑ i, F (fun j => if i = j then 1 else 0) * y i = F y := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ F y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  refine ⟨fun i => F (fun j => if i = j then 1 else 0), fun c hc => ?_, ?_⟩
  · rw [hF c]
    show f (C.mkQ c) = 0
    have h0 : C.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero C).mpr hc
    rw [h0, map_zero]
  · rw [hF x]
    exact hf

/-- Pairing with a fixed word. -/
def dotWith (x : Word ι) : Word ι →ₗ[ZMod 2] ZMod 2 where
  toFun u := ∑ i, u i * x i
  map_add' a b := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' t a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]

theorem exists_low_dual_sep (C : Code ι) {x : Word ι} (hx : x ∉ C) :
    ∃ u ∈ dualCode C, wt u ≤ dualOrder C ∧ ∑ i, u i * x i ≠ 0 := by
  by_contra hall
  push_neg at hall
  obtain ⟨u, hu, hne⟩ := exists_dual_sep C hx
  have hle : Submodule.span (ZMod 2) {v | v ∈ dualCode C ∧ wt v ≤ dualOrder C} ≤
      LinearMap.ker (dotWith x) :=
    Submodule.span_le.mpr fun v hv => LinearMap.mem_ker.mpr (hall v hv.1 hv.2)
  rw [dualOrder_spec] at hle
  exact hne (LinearMap.mem_ker.mp (hle hu))

/-! ### Upper bound -/

theorem marginal_diag (A : Finset ι) (M : Op ι) (a : Word A) :
    marginal A M a a = ∑ x : Word ι, if restrictWord A x = a then M x x else 0 := by
  classical
  unfold marginal
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : restrictWord A x = a
  · rw [if_pos hx, Finset.sum_eq_single x]
    · rw [if_pos ⟨hx, hx, fun _ _ => rfl⟩]
    · intro y _ hy
      refine if_neg fun h => hy ?_
      funext i
      by_cases hi : i ∈ A
      · exact congrFun (h.2.1.trans hx.symm) ⟨i, hi⟩
      · exact (h.2.2 i hi).symm
    · simp
  · rw [if_neg hx]
    exact Finset.sum_eq_zero fun y _ => if_neg fun h => hx h.1

/-- Competitors at order at least `h_D` live on the code. -/
theorem competitor_supported (C : Code ι) {M N : Op ι}
    (hM : codeSupported (C : Set (Word ι)) M) (hN : psd N) {k : ℕ}
    (hk : dualOrder C ≤ k) (hag : marginalAgreement k M N) :
    codeSupported (C : Set (Word ι)) N := by
  classical
  have hcol : ∀ x, x ∉ C → ∀ z, N z x = 0 := by
    intro x hx
    refine psd_zero_col hN ?_
    obtain ⟨u, hu, hwt, hne⟩ := exists_low_dual_sep C hx
    have hA := hag (diffSites u 0) (hwt.trans hk)
    have hent := congrFun (congrFun hA (restrictWord (diffSites u 0) x))
      (restrictWord (diffSites u 0) x)
    rw [marginal_diag, marginal_diag] at hent
    have hzero : (∑ y : Word ι,
        if restrictWord (diffSites u 0) y = restrictWord (diffSites u 0) x
          then M y y else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : restrictWord (diffSites u 0) y = restrictWord (diffSites u 0) x
      · rw [if_pos hy]
        refine hM y y (Or.inl fun hyC => hne ?_)
        rw [← hu y hyC]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : u i = 0
        · simp [hi]
        · have h := congrFun hy ⟨i, (mem_supp u i).mpr hi⟩
          have h' : y i = x i := h
          rw [h']
      · rw [if_neg hy]
    rw [hzero] at hent
    have hre := congrArg Complex.re hent.symm
    rw [Complex.re_sum, Complex.zero_re] at hre
    have hnn : ∀ y ∈ (Finset.univ : Finset (Word ι)), 0 ≤
        (if restrictWord (diffSites u 0) y = restrictWord (diffSites u 0) x
          then N y y else 0).re := by
      intro y _
      by_cases hy : restrictWord (diffSites u 0) y = restrictWord (diffSites u 0) x
      · rw [if_pos hy]
        exact psd_diag_nonneg hN y
      · rw [if_neg hy, Complex.zero_re]
    have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre x (Finset.mem_univ x)
    rwa [if_pos rfl] at h
  rintro x y (h | h)
  · rw [hN.1 x y, hcol x h y, star_zero]
  · exact hcol y h x

theorem phaseMemory_supported (C : Code ι) (ζ : Word ι → ℂ) :
    codeSupported (C : Set (Word ι)) (phaseMemory C ζ) := by
  rintro x y (h | h)
  · have h' : x ∉ C := h
    simp [phaseMemory, phaseAmplitude, h']
  · have h' : y ∉ C := h
    simp [phaseMemory, phaseAmplitude, h']

theorem phaseAmplitude_ne_zero (C : Code ι) (ζ : Word ι → ℂ) (hζ : ∀ c ∈ C, ‖ζ c‖ = 1)
    {x : Word ι} (hx : x ∈ C) : phaseAmplitude C ζ x ≠ 0 := by
  intro h0
  have h := amplitude_mul_star C ζ hζ hx
  rw [h0, zero_mul] at h
  exact inv_ne_zero (pow_ne_zero _ two_ne_zero) h.symm

/-- The support of a minimum word is an information set. -/
theorem minWord_injOn {C : Code ι} (hC : DistanceSaturated C) {g : Word ι}
    (hg : IsMinWord C g) :
    Set.InjOn (restrictWord (diffSites g 0)) (C : Set (Word ι)) := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨i, hgi, hi⟩ := hC.minWords_meet g hg (x - y) (C.sub_mem hx hy)
    (sub_ne_zero.mpr hne)
  have h := congrFun hxy ⟨i, (mem_supp g i).mpr hgi⟩
  have h' : x i = y i := h
  exact hi (by rw [Pi.sub_apply, h', sub_self])

/-- **Upper bound of DS(b).** Every phase memory of a distance-saturated code is
determined by its marginals of order `max(h_D, d)`. -/
theorem uda_saturated {C : Code ι} (hC : DistanceSaturated C) (ζ : Word ι → ℂ)
    (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) :
    UDA (max (dualOrder C) (minDist C)) (phaseMemory C ζ) := by
  refine ⟨density_phaseMemory C ζ hζ, fun N hN hag => ?_⟩
  have hNs := competitor_supported C (phaseMemory_supported C ζ) hN.1 (le_max_left _ _) hag
  let a : Word ι → ℂ := phaseAmplitude C ζ
  have ha : ∀ x ∈ C, star (a x) ≠ 0 :=
    fun x hx => star_ne_zero.mpr (phaseAmplitude_ne_zero C ζ hζ hx)
  have hentry : ∀ g, IsMinWord C g → ∀ x ∈ C, ∀ y ∈ C,
      outsideEq (diffSites g 0) x y → N x y = a x * star (a y) := by
    intro g hg x hx y hy hout
    have hA := hag (diffSites g 0) (hg.2.2.le.trans (le_max_right _ _))
    have h1 := marginal_entry_of_injective_restriction (C : Set (Word ι)) N hNs
      (diffSites g 0) (minWord_injOn hC hg) x y hx hy hout
    have h2 := marginal_entry_of_injective_restriction (C : Set (Word ι))
      (phaseMemory C ζ) (phaseMemory_supported C ζ)
      (diffSites g 0) (minWord_injOn hC hg) x y hx hy hout
    rw [← h1, ← hA, h2]
    rfl
  obtain ⟨g₀, hg₀⟩ := exists_minWord hC.nontrivial
  have hdiag : ∀ x ∈ C, N x x = a x * star (a x) :=
    fun x hx => hentry g₀ hg₀ x hx x hx fun _ _ => rfl
  -- one step along a minimum word
  have hstep : ∀ g, IsMinWord C g → ∀ z, ∀ y ∈ C,
      N z y * star (a (y + g)) = N z (y + g) * star (a y) := by
    intro g hg z y hy
    have hy' : y + g ∈ C := C.add_mem hy hg.1
    have hoff : ∀ i, i ∉ diffSites g 0 → g i = 0 := by
      intro i hi
      by_contra h
      exact hi ((mem_supp g i).mpr h)
    have e12 := hentry g hg y hy (y + g) hy' (fun i hi => by
      rw [Pi.add_apply, hoff i hi, add_zero])
    have e21 := hentry g hg (y + g) hy' y hy (fun i hi => by
      rw [Pi.add_apply, hoff i hi, add_zero])
    have e11 := hdiag y hy
    have e22 := hdiag (y + g) hy'
    have hq : form N (star (a (y + g)) • basisVec y + (-star (a y)) • basisVec (y + g))
        (star (a (y + g)) • basisVec y + (-star (a y)) • basisVec (y + g)) = 0 := by
      simp only [form_add_left, form_add_right, form_smul_left, form_smul_right,
        form_basis_basis, e11, e12, e21, e22, star_neg, star_star]
      ring
    have hk := psd_kernel hN.1 _ (by rw [hq, Complex.zero_re]) z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      mul_left_comm (N z _), ← Finset.mul_sum, sum_mul_basis] at hk
    linear_combination hk
  -- propagate over the span of the minimum words, which is the code
  have hall : ∀ h ∈ Submodule.span (ZMod 2) {c | IsMinWord C c}, ∀ z, ∀ y ∈ C,
      N z y * star (a (y + h)) = N z (y + h) * star (a y) := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem g hg => exact hstep g hg
    | zero =>
      intro z y _
      rw [add_zero]
    | add h₁ h₂ m₁ m₂ ih₁ ih₂ =>
      intro z y hy
      rw [hC.minWords_span] at m₁
      have hy₁ : y + h₁ ∈ C := C.add_mem hy m₁
      have e₁ := ih₁ z y hy
      have e₂ := ih₂ z (y + h₁) hy₁
      rw [← add_assoc]
      refine mul_right_cancel₀ (ha _ hy₁) ?_
      linear_combination star (a (y + h₁ + h₂)) * e₁ + star (a y) * e₂
    | smul t h₁ _ ih =>
      intro z y hy
      by_cases ht : t = 0
      · rw [ht, zero_smul, add_zero]
      · rw [zmod2_eq_one t ht, one_smul]
        exact ih z y hy
  ext x y
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ C
    · have h := hall (y - x) (by rw [hC.minWords_span]; exact C.sub_mem hy hx) x x hx
      rw [add_sub_cancel, hdiag x hx] at h
      show N x y = a x * star (a y)
      refine mul_right_cancel₀ (ha x hx) ?_
      linear_combination -h
    · rw [hNs x y (Or.inr hy), phaseMemory_supported C ζ x y (Or.inr hy)]
  · rw [hNs x y (Or.inl hx), phaseMemory_supported C ζ x y (Or.inl hx)]

/-! ### Lower bound by the dual -/

/-- Below `h_D` the uniform memory has the same marginals as a translate of itself. -/
theorem not_uda_below_dualOrder (C : Code ι) {k : ℕ} (hk : k < dualOrder C) :
    ¬ UDA k (phaseMemory C (fun _ => 1)) := by
  classical
  intro hU
  let E : Code ι := Submodule.span (ZMod 2) {v | v ∈ dualCode C ∧ wt v ≤ k}
  have hEle : E ≤ dualCode C := Submodule.span_le.mpr fun v hv => hv.1
  have hEne : E ≠ dualCode C := fun h => absurd (Nat.sInf_le (s := {w | Submodule.span
    (ZMod 2) {v | v ∈ dualCode C ∧ wt v ≤ w} = dualCode C}) h) (not_le.mpr hk)
  obtain ⟨u₀, hu₀, hu₀E⟩ : ∃ u ∈ dualCode C, u ∉ E := by
    by_contra hall
    push_neg at hall
    exact hEne (le_antisymm hEle hall)
  obtain ⟨x₀, hx₀, hne⟩ := exists_dual_sep E hu₀E
  have hx₀C : x₀ ∉ C := by
    intro h
    apply hne
    rw [← hu₀ x₀ h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let ρ : Op ι := phaseMemory C (fun _ => 1)
  let τ : Op ι := fun x y => ρ (x + x₀) (y + x₀)
  have hτ : density τ := by
    refine ⟨psd_rankOne (fun x => phaseAmplitude C (fun _ => 1) (x + x₀)), ?_⟩
    rw [← hU.1.2]
    exact Equiv.sum_comp (Equiv.addRight x₀) (fun x => ρ x x)
  have hag : marginalAgreement k ρ τ := by
    intro A hA
    -- `x₀` agrees on `A` with a codeword
    let W : Code ι :=
      { carrier := {w | ∀ i ∈ A, w i = 0}
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {a b} ha hb i hi => by
          rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
        smul_mem' := fun t a ha i hi => by
          rw [Pi.smul_apply, ha i hi, smul_zero] }
    have hmem : x₀ ∈ C ⊔ W := by
      by_contra hnot
      obtain ⟨u, hu, hux⟩ := exists_dual_sep (C ⊔ W) hnot
      have huC : u ∈ dualCode C := fun c hc => hu c (Submodule.mem_sup_left hc)
      have huA : ∀ i, i ∉ A → u i = 0 := by
        intro i hi
        have hw : (fun j => if j = i then 1 else 0 : Word ι) ∈ W := by
          intro j hj
          have hji : j ≠ i := by
            rintro rfl
            exact hi hj
          exact if_neg hji
        have h := hu _ (Submodule.mem_sup_right hw)
        simpa using h
      have hsub : diffSites u 0 ⊆ A := by
        intro i hi
        by_contra h
        exact (mem_supp u i).mp hi (huA i h)
      have huE : u ∈ E :=
        Submodule.subset_span ⟨huC, (Finset.card_le_card hsub).trans hA⟩
      apply hux
      rw [← hx₀ u huE]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    obtain ⟨c, hc, w, hw, hcw⟩ := Submodule.mem_sup.mp hmem
    have hwA : ∀ i ∈ A, w i = 0 := hw
    have hamp : ∀ x : Word ι, phaseAmplitude C (fun _ => 1) (x + x₀) =
        phaseAmplitude C (fun _ => 1) (x + w) := by
      intro x
      have hiff : x + x₀ ∈ C ↔ x + w ∈ C := by
        have e : x + x₀ = (x + w) + c := by
          rw [← hcw]
          abel
        rw [e]
        exact C.add_mem_iff_left hc
      simp only [phaseAmplitude, hiff]
    have hτ' : ∀ x y, τ x y = ρ (x + w) (y + w) := by
      intro x y
      show phaseAmplitude C (fun _ => 1) (x + x₀) *
        star (phaseAmplitude C (fun _ => 1) (y + x₀)) = _
      rw [hamp x, hamp y]
      rfl
    have hres : ∀ x : Word ι, restrictWord A (x + w) = restrictWord A x := by
      intro x
      funext i
      show x i + w i = x i
      rw [hwA i i.2, add_zero]
    have hout : ∀ x y : Word ι, outsideEq A (x + w) (y + w) ↔ outsideEq A x y := by
      intro x y
      simp only [outsideEq, Pi.add_apply, add_left_inj]
    ext p q
    unfold marginal
    rw [← Equiv.sum_comp (Equiv.addRight w)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight w)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_addRight, hres, hout, hτ']
  have heq := hU.2 τ hτ hag
  have h0 : τ 0 0 = 0 := by
    show phaseMemory C (fun _ => 1) (0 + x₀) (0 + x₀) = 0
    rw [zero_add]
    exact phaseMemory_supported C _ x₀ x₀ (Or.inl hx₀C)
  have hne0 : phaseAmplitude C (fun _ => 1) (0 : Word ι) ≠ 0 :=
    phaseAmplitude_ne_zero C _ (fun _ _ => norm_one) C.zero_mem
  rw [heq] at h0
  exact mul_ne_zero hne0 (star_ne_zero.mpr hne0) h0

theorem detOrder_spec (C : Code ι) (ζ : Word ι → ℂ) (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) :
    UDA (detOrder (phaseMemory C ζ)) (phaseMemory C ζ) :=
  Nat.sInf_mem (s := {k | UDA k (phaseMemory C ζ)})
    ⟨_, uda_card (density_phaseMemory C ζ hζ)⟩

theorem uniform_lower (C : Code ι) (hC : C ≠ ⊥) :
    max (dualOrder C) (minDist C) ≤ detOrder (phaseMemory C (fun _ => 1)) := by
  have hu : ∀ c ∈ C, ‖(fun _ => 1 : Word ι → ℂ) c‖ = 1 := fun _ _ => norm_one
  have hs := detOrder_spec C _ hu
  refine max_le ?_ ?_
  · by_contra h
    exact not_uda_below_dualOrder C (not_le.mp h) hs
  · by_contra h
    exact not_uda_below_distance C _ hC hu (not_le.mp h) hs

theorem uniform_isClifford (C : Code ι) : IsCliffordPhase C (fun _ => 1) :=
  ⟨1, norm_one, fun _ => 0, 0, rfl, fun x y => by simp, fun x => by simp⟩

theorem clifford_norm {C : Code ι} {ζ : Word ι → ℂ} (h : IsCliffordPhase C ζ) :
    ∀ c ∈ C, ‖ζ c‖ = 1 := by
  obtain ⟨θ, hθ, Q, _, _, _, hQ⟩ := h
  intro c hc
  have e := hQ ⟨c, hc⟩
  have e' : ζ c = θ * Complex.I ^ (Q ⟨c, hc⟩).val := e
  rw [e', norm_mul, hθ, norm_pow, Complex.norm_I, one_pow, one_mul]

theorem uniform_order {C : Code ι} (hC : DistanceSaturated C) :
    detOrder (phaseMemory C (fun _ => 1)) = max (dualOrder C) (minDist C) :=
  le_antisymm (Nat.sInf_le (uda_saturated hC _ fun _ _ => norm_one))
    (uniform_lower C hC.nontrivial)

theorem worstOrder_eq {C : Code ι} (hC : DistanceSaturated C) :
    worstOrder C = max (dualOrder C) (minDist C) := by
  refine IsGreatest.csSup_eq ⟨⟨_, fun _ _ => norm_one, uniform_order hC⟩, ?_⟩
  rintro _ ⟨ζ, hζ, rfl⟩
  exact Nat.sInf_le (uda_saturated hC ζ hζ)

theorem cliffordOrder_eq {C : Code ι} (hC : DistanceSaturated C) :
    cliffordOrder C = max (dualOrder C) (minDist C) := by
  refine IsGreatest.csSup_eq ⟨⟨_, uniform_isClifford C, uniform_order hC⟩, ?_⟩
  rintro _ ⟨ζ, hζ, rfl⟩
  exact Nat.sInf_le (uda_saturated hC ζ (clifford_norm hζ))

end Nightfall.DistanceSaturation
