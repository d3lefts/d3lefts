import SWStatements
import DSDetermination

namespace Nightfall.SpanWeight

open Nightfall.GBC Nightfall.DistanceSaturation

section Lemmas
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The subcode spanned by the codewords of weight at most `k`. -/
def low (C : Code ι) (k : ℕ) : Code ι :=
  Submodule.span (ZMod 2) {c | c ∈ C ∧ wt c ≤ k}

theorem low_le (C : Code ι) (k : ℕ) : low C k ≤ C :=
  Submodule.span_le.mpr fun _ hc => hc.1

theorem mem_low {C : Code ι} {k : ℕ} {c : Word ι} (hc : c ∈ C) (hw : wt c ≤ k) :
    c ∈ low C k :=
  Submodule.subset_span ⟨hc, hw⟩

theorem low_spanWeight (C : Code ι) : low C (spanWeight C) = C := by
  refine Nat.sInf_mem
    (s := {w | Submodule.span (ZMod 2) {c | c ∈ C ∧ wt c ≤ w} = C}) ?_
  refine ⟨Fintype.card ι, le_antisymm (Submodule.span_le.mpr fun c hc => hc.1) ?_⟩
  exact fun c hc => Submodule.subset_span ⟨hc, Finset.card_le_univ _⟩

theorem low_lt {C : Code ι} {k : ℕ} (hk : k < spanWeight C) : low C k < C := by
  refine lt_of_le_of_ne (low_le C k) fun h => ?_
  exact absurd (Nat.sInf_le
    (s := {w | Submodule.span (ZMod 2) {c | c ∈ C ∧ wt c ≤ w} = C}) h) (not_le.mpr hk)

/-- A word outside a code is separated from it by a dual word. -/
theorem exists_sep (E : Code ι) {x : Word ι} (hx : x ∉ E) :
    ∃ u : Word ι, (∀ c ∈ E, ∑ i, u i * c i = 0) ∧ ∑ i, u i * x i ≠ 0 := by
  have hq : E.mkQ x ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero E).mp h)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ZMod 2) (Word ι ⧸ E), f (E.mkQ x) ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hq ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) (E.mkQ x)).mp hall)
  let F : Word ι →ₗ[ZMod 2] ZMod 2 := f.comp E.mkQ
  have hF : ∀ y : Word ι, ∑ i, F (fun j => if i = j then 1 else 0) * y i = F y := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ F y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  refine ⟨fun i => F (fun j => if i = j then 1 else 0), fun c hc => ?_, ?_⟩
  · rw [hF c]
    show f (E.mkQ c) = 0
    have h0 : E.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero E).mpr hc
    rw [h0, map_zero]
  · rw [hF x]
    exact hf

/-- The real character `x ↦ (-1)^(u·x)`. -/
noncomputable def chi (u x : Word ι) : ℂ := if ∑ i, u i * x i = 0 then 1 else -1

theorem norm_chi (u x : Word ι) : ‖chi u x‖ = 1 := by
  unfold chi
  split_ifs <;> simp

theorem chi_mul_star (u x : Word ι) : chi u x * star (chi u x) = 1 := by
  unfold chi
  split_ifs <;> simp

theorem phaseAmplitude_twist (C : Code ι) (ζ : Word ι → ℂ) (u x : Word ι) :
    phaseAmplitude C (fun y => ζ y * chi u y) x = phaseAmplitude C ζ x * chi u x := by
  by_cases hx : x ∈ C
  · simp only [phaseAmplitude, if_pos hx, mul_assoc]
  · simp only [phaseAmplitude, if_neg hx, zero_mul]

theorem phaseAmplitude_off (C : Code ι) (ζ : Word ι → ℂ) {x : Word ι} (hx : x ∉ C) :
    phaseAmplitude C ζ x = 0 := by
  simp only [phaseAmplitude, if_neg hx]

theorem phaseAmplitude_ne (C : Code ι) (ζ : Word ι → ℂ) (hζ : ∀ c ∈ C, ‖ζ c‖ = 1)
    {x : Word ι} (hx : x ∈ C) : phaseAmplitude C ζ x ≠ 0 := by
  intro h0
  have h := amplitude_mul_star C ζ hζ hx
  rw [h0, zero_mul] at h
  exact inv_ne_zero (pow_ne_zero _ two_ne_zero) h.symm

theorem twin (C : Code ι) (ζ : Word ι → ℂ) (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {k : ℕ}
    (hk : k < spanWeight C) :
    ∃ ζ' : Word ι → ℂ, (∀ c ∈ C, ‖ζ' c‖ = 1) ∧
      marginalAgreement k (phaseMemory C ζ) (phaseMemory C ζ') ∧
      phaseMemory C ζ' ≠ phaseMemory C ζ := by
  classical
  obtain ⟨c₀, hc₀, hc₀E⟩ := SetLike.exists_of_lt (low_lt hk)
  obtain ⟨u, hu, hne⟩ := exists_sep (low C k) hc₀E
  refine ⟨fun y => ζ y * chi u y, fun c hc => ?_, ?_, ?_⟩
  · show ‖ζ c * chi u c‖ = 1
    rw [norm_mul, hζ c hc, norm_chi, one_mul]
  · intro A hA
    have hentry : ∀ x y : Word ι, outsideEq A x y →
        phaseMemory C ζ x y = phaseMemory C (fun y => ζ y * chi u y) x y := by
      intro x y hxy
      simp only [phaseMemory, phaseAmplitude_twist]
      by_cases hx : x ∈ C
      · by_cases hy : y ∈ C
        · have hsub : diffSites (x - y) 0 ⊆ A := by
            intro i hi
            by_contra hiA
            refine (mem_supp (x - y) i).mp hi ?_
            rw [Pi.sub_apply, hxy i hiA, sub_self]
          have h0 := hu (x - y) (mem_low (C.sub_mem hx hy)
            ((Finset.card_le_card hsub).trans hA))
          have hdot : ∑ i, u i * x i = ∑ i, u i * y i := by
            simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h0
            exact sub_eq_zero.mp h0
          have hchi : chi u x = chi u y := by
            unfold chi
            rw [hdot]
          rw [hchi, star_mul']
          linear_combination (-(phaseAmplitude C ζ x * star (phaseAmplitude C ζ y))) *
            chi_mul_star u y
        · rw [phaseAmplitude_off C ζ hy]
          simp
      · rw [phaseAmplitude_off C ζ hx]
        simp
    ext p q
    unfold marginal
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : restrictWord A x = p ∧ restrictWord A y = q ∧ outsideEq A x y
    · rw [if_pos h, if_pos h, hentry x y h.2.2]
    · rw [if_neg h, if_neg h]
  · intro heq
    have h := congrFun (congrFun heq 0) c₀
    simp only [phaseMemory, phaseAmplitude_twist] at h
    have h1 : chi u (0 : Word ι) = 1 := by simp [chi]
    have h2 : chi u c₀ = -1 := if_neg hne
    rw [h1, h2, mul_one, star_mul', star_neg, star_one] at h
    have hz : phaseAmplitude C ζ 0 * star (phaseAmplitude C ζ c₀) = 0 := by
      linear_combination (-1 / 2 : ℂ) * h
    exact mul_ne_zero (phaseAmplitude_ne C ζ hζ C.zero_mem)
      (star_ne_zero.mpr (phaseAmplitude_ne C ζ hζ hc₀)) hz

theorem not_uda_below (C : Code ι) (ζ : Word ι → ℂ) (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {k : ℕ}
    (hk : k < spanWeight C) : ¬ UDA k (phaseMemory C ζ) := by
  intro hU
  obtain ⟨ζ', hζ', hag, hne⟩ := twin C ζ hζ hk
  exact hne (hU.2 _ (density_phaseMemory C ζ' hζ') hag)

theorem relDist_le_wt {C H : Code ι} {c : Word ι} (hc : c ∈ C) (hH : c ∉ H) :
    relDist C H ≤ wt c :=
  Nat.sInf_le ⟨c, hc, hH, rfl⟩

theorem relDist_le_spanWeight {C H : Code ι} (h : H < C) : relDist C H ≤ spanWeight C := by
  by_contra hlt
  have hle : low C (spanWeight C) ≤ H := by
    refine Submodule.span_le.mpr fun c hc => ?_
    by_contra hcH
    exact hlt ((relDist_le_wt hc.1 hcH).trans hc.2)
  rw [low_spanWeight] at hle
  exact absurd hle (not_le_of_gt h)

theorem spanWeight_pos {C : Code ι} (hC : C ≠ ⊥) : 0 < spanWeight C := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply hC
  rw [eq_bot_iff, ← low_spanWeight C, h0]
  refine Submodule.span_le.mpr fun c hc => ?_
  by_contra hne
  have hpos := wt_pos (x := c) fun h => hne (by rw [h]; exact Submodule.zero_mem _)
  have hle : wt c ≤ 0 := hc.2
  omega

theorem exists_hyperplane {C : Code ι} (hC : C ≠ ⊥) :
    ∃ H : Code ι, H ⋖ C ∧ relDist C H = spanWeight C := by
  have hpos := spanWeight_pos hC
  obtain ⟨H, hEH, hcov⟩ := exists_le_covBy_of_lt
    (low_lt (C := C) (k := spanWeight C - 1) (by omega))
  refine ⟨H, hcov, le_antisymm (relDist_le_spanWeight hcov.lt) ?_⟩
  obtain ⟨b, hb, hbH⟩ := SetLike.exists_of_lt hcov.lt
  obtain ⟨c, hc, hcH, hw⟩ := Nat.sInf_mem
    (s := {w | ∃ c ∈ C, c ∉ H ∧ wt c = w}) ⟨wt b, b, hb, hbH, rfl⟩
  by_contra hlt
  have hw' : wt c = relDist C H := hw
  exact hcH (hEH (mem_low hc (by omega)))

theorem minDist_le_spanWeight {C : Code ι} (hC : C ≠ ⊥) : minDist C ≤ spanWeight C := by
  by_contra hlt
  apply hC
  rw [eq_bot_iff, ← low_spanWeight C]
  refine Submodule.span_le.mpr fun c hc => ?_
  by_contra hne
  exact hlt ((minDist_le hc.1 fun h => hne (by rw [h]; exact Submodule.zero_mem _)).trans hc.2)

theorem spanWeight_saturated {C : Code ι} (hC : DistanceSaturated C) :
    spanWeight C = minDist C := by
  refine le_antisymm (Nat.sInf_le ?_) (minDist_le_spanWeight hC.nontrivial)
  refine le_antisymm (Submodule.span_le.mpr fun c hc => hc.1) ?_
  conv_lhs => rw [← hC.minWords_span]
  exact Submodule.span_mono fun c hc => ⟨hc.1, hc.2.2.le⟩

end Lemmas

theorem phaseTwin : claimPhaseTwin := by
  intro ι _ _ C ζ hζ k hk
  exact twin C ζ hζ hk

/-- Every phase memory needs marginals of order at least `σ(C)`. -/
theorem spanLower : claimSpanLower := by
  intro ι _ _ C ζ hζ
  refine ⟨?_, fun k hk => not_uda_below C ζ hζ hk⟩
  by_contra hlt
  exact not_uda_below C ζ hζ (not_le.mp hlt) (Nat.sInf_mem
    (s := {k | UDA k (phaseMemory C ζ)}) ⟨_, uda_card (density_phaseMemory C ζ hζ)⟩)

theorem subcode : claimSubcode := by
  intro ι _ _ C H h
  exact relDist_le_spanWeight h

theorem hyperplane : claimHyperplane := by
  intro ι _ _ C hC
  refine ⟨exists_hyperplane hC, ?_⟩
  rintro _ ⟨H, hH, rfl⟩
  exact relDist_le_spanWeight hH.lt

theorem distance : claimDistance := by
  intro ι _ _ C hC
  exact ⟨minDist_le_spanWeight hC, spanWeight_saturated⟩

end Nightfall.SpanWeight
