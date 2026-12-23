import SWOrderStatements
import Main
import DSOrder

namespace Nightfall.SpanWeight

open Nightfall.GBC Nightfall.DistanceSaturation

section Lemmas
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem injOn_of_meets {C : Code ι} {g : Word ι} (hg : Meets C g) :
    Set.InjOn (restrictWord (diffSites g 0)) (C : Set (Word ι)) := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨i, hgi, hi⟩ := hg (x - y) (C.sub_mem hx hy) (sub_ne_zero.mpr hne)
  have h' : x i = y i := congrFun hxy ⟨i, (mem_supp g i).mpr hgi⟩
  exact hi (by rw [Pi.sub_apply, h', sub_self])

theorem uda_reached {C : Code ι} (hC : C ≠ ⊥) (hR : Reached C) (ζ : Word ι → ℂ)
    (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) :
    UDA (max (dualOrder C) (spanWeight C)) (phaseMemory C ζ) := by
  refine ⟨density_phaseMemory C ζ hζ, fun N hN hag => ?_⟩
  have hNs := competitor_supported C (phaseMemory_supported C ζ) hN.1 (le_max_left _ _) hag
  let S : Set (Word ι) := {g | g ∈ C ∧ wt g ≤ spanWeight C ∧ Meets C g}
  have hspan : Submodule.span (ZMod 2) S = C := hR
  let a : Word ι → ℂ := phaseAmplitude C ζ
  have ha : ∀ x ∈ C, star (a x) ≠ 0 :=
    fun x hx => star_ne_zero.mpr (phaseAmplitude_ne_zero C ζ hζ hx)
  have hentry : ∀ g ∈ S, ∀ x ∈ C, ∀ y ∈ C,
      outsideEq (diffSites g 0) x y → N x y = a x * star (a y) := by
    intro g hg x hx y hy hout
    have hA := hag (diffSites g 0) (le_trans hg.2.1 (le_max_right _ _))
    have h1 := marginal_entry_of_injective_restriction (C : Set (Word ι)) N hNs
      (diffSites g 0) (injOn_of_meets hg.2.2) x y hx hy hout
    have h2 := marginal_entry_of_injective_restriction (C : Set (Word ι))
      (phaseMemory C ζ) (phaseMemory_supported C ζ)
      (diffSites g 0) (injOn_of_meets hg.2.2) x y hx hy hout
    rw [← h1, ← hA, h2]
    rfl
  obtain ⟨g₀, hg₀⟩ : S.Nonempty := by
    by_contra hne
    apply hC
    rw [← hspan, Set.not_nonempty_iff_eq_empty.mp hne, Submodule.span_empty]
  have hdiag : ∀ x ∈ C, N x x = a x * star (a x) :=
    fun x hx => hentry g₀ hg₀ x hx x hx fun _ _ => rfl
  have hstep : ∀ g ∈ S, ∀ z, ∀ y ∈ C,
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
  have hall : ∀ h ∈ Submodule.span (ZMod 2) S, ∀ z, ∀ y ∈ C,
      N z y * star (a (y + h)) = N z (y + h) * star (a y) := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem g hg => exact hstep g hg
    | zero =>
      intro z y _
      rw [add_zero]
    | add h₁ h₂ m₁ m₂ ih₁ ih₂ =>
      intro z y hy
      rw [hspan] at m₁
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
    · have h := hall (y - x) (by rw [hspan]; exact C.sub_mem hy hx) x x hx
      rw [add_sub_cancel, hdiag x hx] at h
      show N x y = a x * star (a y)
      refine mul_right_cancel₀ (ha x hx) ?_
      linear_combination -h
    · rw [hNs x y (Or.inr hy), phaseMemory_supported C ζ x y (Or.inr hy)]
  · rw [hNs x y (Or.inl hx), phaseMemory_supported C ζ x y (Or.inl hx)]

theorem span_le_detOrder (C : Code ι) (ζ : Word ι → ℂ) (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) :
    spanWeight C ≤ detOrder (phaseMemory C ζ) := by
  by_contra h
  exact not_uda_below C ζ hζ (not_le.mp h) (detOrder_spec C ζ hζ)

theorem uniform_reached {C : Code ι} (hC : C ≠ ⊥) (hR : Reached C) :
    detOrder (phaseMemory C (fun _ => 1)) = max (dualOrder C) (spanWeight C) := by
  have hu : ∀ c ∈ C, ‖(fun _ => 1 : Word ι → ℂ) c‖ = 1 := fun _ _ => norm_one
  refine le_antisymm (Nat.sInf_le (uda_reached hC hR _ hu)) (max_le ?_ ?_)
  · exact (le_max_left _ _).trans (uniform_lower C hC)
  · exact span_le_detOrder C _ hu

theorem reached_of_intersecting {C : Code ι} (hI : Intersecting C) : Reached C := by
  refine le_antisymm (Submodule.span_le.mpr fun g hg => hg.1) ?_
  conv_lhs => rw [← low_spanWeight C]
  refine Submodule.span_le.mpr fun g hg => ?_
  by_cases h0 : g = 0
  · rw [h0]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨hg.1, hg.2, hI g hg.1 h0⟩

theorem reached_of_saturated {C : Code ι} (hS : DistanceSaturated C) : Reached C := by
  refine le_antisymm (Submodule.span_le.mpr fun g hg => hg.1) ?_
  conv_lhs => rw [← hS.minWords_span]
  exact Submodule.span_mono fun g hg =>
    ⟨hg.1, (spanWeight_saturated hS).symm ▸ hg.2.2.le, hS.minWords_meet g hg⟩

end Lemmas

/-- The worst-phase formula under the common hypothesis. -/
theorem worstPhase : claimWorstPhase := by
  intro ι _ _ C hC hR
  refine ⟨?_, ?_, fun ζ hζ => ⟨uda_reached hC hR ζ hζ, span_le_detOrder C ζ hζ⟩⟩
  · refine IsGreatest.csSup_eq ⟨⟨_, fun _ _ => norm_one, uniform_reached hC hR⟩, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    exact Nat.sInf_le (uda_reached hC hR ζ hζ)
  · refine IsGreatest.csSup_eq ⟨⟨_, uniform_isClifford C, uniform_reached hC hR⟩, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    exact Nat.sInf_le (uda_reached hC hR ζ (clifford_norm hζ))

theorem everyPhase : claimEveryPhase := by
  intro ι _ _ C hC hR hle ζ hζ
  refine le_antisymm ?_ (span_le_detOrder C ζ hζ)
  have h := uda_reached hC hR ζ hζ
  rw [max_eq_right hle] at h
  exact Nat.sInf_le h

theorem intersecting : claimIntersecting := by
  intro ι _ _ C hC hI
  have hR := reached_of_intersecting hI
  exact ⟨(worstPhase ι C hC hR).1, everyPhase ι C hC hR⟩

theorem reached : claimReached := by
  intro ι _ _ C
  exact ⟨reached_of_intersecting, reached_of_saturated⟩

end Nightfall.SpanWeight
