import SWTensorStatements
import OrderMain

namespace Nightfall.SpanWeight

open Nightfall.GBC Nightfall.DistanceSaturation

section Lemmas
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Combine the columns of `M` with coefficients `v`. -/
def colComb (v : Word κ) : Word (ι × κ) →ₗ[ZMod 2] Word ι where
  toFun M := fun i => ∑ j, M (i, j) * v j
  map_add' a b := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' t a := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]

/-- Combine the rows of `M` with coefficients `u`. -/
def rowComb (u : Word ι) : Word (ι × κ) →ₗ[ZMod 2] Word κ where
  toFun M := fun j => ∑ i, M (i, j) * u i
  map_add' a b := by
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' t a := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]

theorem colComb_apply (v : Word κ) (M : Word (ι × κ)) (i : ι) :
    colComb v M i = ∑ j, M (i, j) * v j := rfl

theorem rowComb_apply (u : Word ι) (M : Word (ι × κ)) (j : κ) :
    rowComb u M j = ∑ i, M (i, j) * u i := rfl

theorem colComb_mem {C₁ : Code ι} {C₂ : Code κ} {M : Word (ι × κ)}
    (hM : M ∈ tensorCode C₁ C₂) (v : Word κ) : colComb v M ∈ C₁ := by
  have e : colComb v M = ∑ j, v j • col M j := by
    funext i
    rw [colComb_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    show M (i, j) * v j = v j * M (i, j)
    exact mul_comm _ _
  rw [e]
  exact Submodule.sum_mem _ fun j _ => C₁.smul_mem _ (col_mem hM j)

theorem wt_colComb_le (v : Word κ) (M : Word (ι × κ)) : wt (colComb v M) ≤ wt M := by
  rw [wt_eq_sum, wt_rows M]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : colComb v M i = 0
  · simp [h]
  · have hr : row M i ≠ 0 := by
      intro h0
      apply h
      rw [colComb_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : M (i, j) = 0 := congrFun h0 j
      rw [hj, zero_mul]
    rw [if_pos h]
    exact wt_pos hr

theorem wt_rowComb_le (u : Word ι) (M : Word (ι × κ)) : wt (rowComb u M) ≤ wt M := by
  rw [wt_eq_sum, wt_cols M]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : rowComb u M j = 0
  · simp [h]
  · have hr : col M j ≠ 0 := by
      intro h0
      apply h
      rw [rowComb_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : M (i, j) = 0 := congrFun h0 i
      rw [hi, zero_mul]
    rw [if_pos h]
    exact wt_pos hr

theorem colComb_dual {C₁ : Code ι} {C₂ : Code κ} {M : Word (ι × κ)}
    (hM : M ∈ dualCode (tensorCode C₁ C₂)) {c : Word κ} (hc : c ∈ C₂) :
    colComb c M ∈ dualCode C₁ := by
  intro a ha
  have h := hM (prodWord a c) (prodWord_mem ha hc)
  rw [Fintype.sum_prod_type] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [colComb_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  show M (i, j) * c j * a i = M (i, j) * (a i * c j)
  ring

theorem rowComb_dual {C₁ : Code ι} {C₂ : Code κ} {M : Word (ι × κ)}
    (hM : M ∈ dualCode (tensorCode C₁ C₂)) {c : Word ι} (hc : c ∈ C₁) :
    rowComb c M ∈ dualCode C₂ := by
  intro a ha
  have h := hM (prodWord c a) (prodWord_mem hc ha)
  rw [Fintype.sum_prod_type_right] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rowComb_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  show M (i, j) * c i * a j = M (i, j) * (c i * a j)
  ring

theorem exists_one {C : Code ι} (hC : C ≠ ⊥) : ∃ c ∈ C, ∃ i, c i = 1 := by
  obtain ⟨c, hc, hc0, _⟩ := exists_minWord hC
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
  exact ⟨c, hc, i, zmod2_eq_one _ hi⟩

theorem dualOrder_le_left {C₁ : Code ι} {C₂ : Code κ} (h2 : C₂ ≠ ⊥) :
    dualOrder C₁ ≤ dualOrder (tensorCode C₁ C₂) := by
  obtain ⟨c, hc, j, hj⟩ := exists_one h2
  refine Nat.sInf_le (le_antisymm (Submodule.span_le.mpr fun v hv => hv.1) ?_)
  have hle : Submodule.span (ZMod 2) {v | v ∈ dualCode (tensorCode C₁ C₂) ∧
        wt v ≤ dualOrder (tensorCode C₁ C₂)} ≤
      (Submodule.span (ZMod 2) {v | v ∈ dualCode C₁ ∧
        wt v ≤ dualOrder (tensorCode C₁ C₂)}).comap (colComb c) :=
    Submodule.span_le.mpr fun M hM => Submodule.subset_span
      ⟨colComb_dual hM.1 hc, (wt_colComb_le c M).trans hM.2⟩
  rw [dualOrder_spec] at hle
  intro v hv
  have h : colComb c (colEmb j v) ∈ _ := hle (colEmb_dual (C₂ := C₂) j hv)
  have e : colComb c (colEmb j v) = v := by
    funext i
    rw [colComb_apply]
    simp [colEmb_apply, hj]
  rwa [e] at h

theorem dualOrder_le_right {C₁ : Code ι} {C₂ : Code κ} (h1 : C₁ ≠ ⊥) :
    dualOrder C₂ ≤ dualOrder (tensorCode C₁ C₂) := by
  obtain ⟨c, hc, i, hi⟩ := exists_one h1
  refine Nat.sInf_le (le_antisymm (Submodule.span_le.mpr fun v hv => hv.1) ?_)
  have hle : Submodule.span (ZMod 2) {v | v ∈ dualCode (tensorCode C₁ C₂) ∧
        wt v ≤ dualOrder (tensorCode C₁ C₂)} ≤
      (Submodule.span (ZMod 2) {v | v ∈ dualCode C₂ ∧
        wt v ≤ dualOrder (tensorCode C₁ C₂)}).comap (rowComb c) :=
    Submodule.span_le.mpr fun M hM => Submodule.subset_span
      ⟨rowComb_dual hM.1 hc, (wt_rowComb_le c M).trans hM.2⟩
  rw [dualOrder_spec] at hle
  intro v hv
  have h : rowComb c (rowEmb i v) ∈ _ := hle (rowEmb_dual (C₁ := C₁) i hv)
  have e : rowComb c (rowEmb i v) = v := by
    funext j
    rw [rowComb_apply]
    simp [rowEmb_apply, hi]
  rwa [e] at h

theorem spanWeight_tensor_le (C₁ : Code ι) (C₂ : Code κ) :
    spanWeight (tensorCode C₁ C₂) ≤ spanWeight C₁ * spanWeight C₂ := by
  refine Nat.sInf_le ?_
  show low (tensorCode C₁ C₂) (spanWeight C₁ * spanWeight C₂) = tensorCode C₁ C₂
  refine le_antisymm (low_le _ _) (Submodule.span_le.mpr ?_)
  rintro _ ⟨u, hu, v, hv, rfl⟩
  have step1 : ∀ v' ∈ C₂, wt v' ≤ spanWeight C₂ → ∀ u' ∈ C₁,
      prodWord u' v' ∈ low (tensorCode C₁ C₂) (spanWeight C₁ * spanWeight C₂) := by
    intro v' hv' hw' u' hu'
    have hle : low C₁ (spanWeight C₁) ≤
        (low (tensorCode C₁ C₂) (spanWeight C₁ * spanWeight C₂)).comap
          ((prodL (ι := ι) (κ := κ)).flip v') :=
      Submodule.span_le.mpr fun a ha => mem_low (prodWord_mem ha.1 hv')
        (by rw [wt_prodWord]; exact Nat.mul_le_mul ha.2 hw')
    rw [low_spanWeight] at hle
    exact hle hu'
  have hle : low C₂ (spanWeight C₂) ≤
      (low (tensorCode C₁ C₂) (spanWeight C₁ * spanWeight C₂)).comap
        (prodL (ι := ι) (κ := κ) u) :=
    Submodule.span_le.mpr fun b hb => step1 b hb.1 hb.2 u hu
  rw [low_spanWeight] at hle
  exact hle hv

theorem le_spanWeight_tensor {C₁ : Code ι} {C₂ : Code κ} (h1 : C₁ ≠ ⊥) (h2 : C₂ ≠ ⊥) :
    spanWeight C₁ * spanWeight C₂ ≤ spanWeight (tensorCode C₁ C₂) := by
  have p1 := spanWeight_pos h1
  have p2 := spanWeight_pos h2
  obtain ⟨c₁, hc₁, hn₁⟩ := SetLike.exists_of_lt
    (low_lt (C := C₁) (k := spanWeight C₁ - 1) (by omega))
  obtain ⟨c₂, hc₂, hn₂⟩ := SetLike.exists_of_lt
    (low_lt (C := C₂) (k := spanWeight C₂ - 1) (by omega))
  obtain ⟨u₁, hu₁, hx₁⟩ := exists_sep _ hn₁
  obtain ⟨u₂, hu₂, hx₂⟩ := exists_sep _ hn₂
  by_contra hlt
  rw [not_le] at hlt
  -- the functional `u₁ ⊗ u₂` vanishes on every product-code word of low weight
  have hvan : ∀ M ∈ tensorCode C₁ C₂, wt M ≤ spanWeight (tensorCode C₁ C₂) →
      ∑ i, u₁ i * colComb u₂ M i = 0 := by
    intro M hM hw
    refine hu₁ _ (mem_low (colComb_mem hM u₂) ?_)
    have hrows : wt (colComb u₂ M) * spanWeight C₂ ≤ wt M := by
      rw [wt_eq_sum, wt_rows M, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : colComb u₂ M i = 0
      · simp [h]
      · rw [if_pos h, one_mul]
        by_contra hsmall
        apply h
        have h0 := hu₂ (row M i) (mem_low (row_mem hM i) (by omega))
        rw [colComb_apply, ← h0]
        refine Finset.sum_congr rfl fun j _ => ?_
        show M (i, j) * u₂ j = u₂ j * M (i, j)
        exact mul_comm _ _
    have hprod : wt (colComb u₂ M) * spanWeight C₂ < spanWeight C₁ * spanWeight C₂ :=
      lt_of_le_of_lt (hrows.trans hw) hlt
    have := Nat.lt_of_mul_lt_mul_right hprod
    omega
  have hle : low (tensorCode C₁ C₂) (spanWeight (tensorCode C₁ C₂)) ≤
      (LinearMap.ker ((dotWith u₁).comp (colComb (ι := ι) u₂))) := by
    refine Submodule.span_le.mpr fun M hM => LinearMap.mem_ker.mpr ?_
    show ∑ i, colComb u₂ M i * u₁ i = 0
    rw [← hvan M hM.1 hM.2]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [low_spanWeight] at hle
  have hz : ∑ i, colComb u₂ (prodWord c₁ c₂) i * u₁ i = 0 :=
    LinearMap.mem_ker.mp (hle (prodWord_mem hc₁ hc₂))
  have hf : ∑ i, colComb u₂ (prodWord c₁ c₂) i * u₁ i =
      (∑ i, u₁ i * c₁ i) * ∑ j, u₂ j * c₂ j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [colComb_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show c₁ i * c₂ j * u₂ j * u₁ i = u₁ i * c₁ i * (u₂ j * c₂ j)
    ring
  rw [hf] at hz
  exact mul_ne_zero hx₁ hx₂ hz

theorem intersecting_tensor {C₁ : Code ι} {C₂ : Code κ} (h1 : Intersecting C₁)
    (h2 : Intersecting C₂) : Intersecting (tensorCode C₁ C₂) := by
  intro a ha ha0 b hb hb0
  obtain ⟨⟨i₀, j₀⟩, h₀⟩ := Function.ne_iff.mp ha0
  obtain ⟨⟨i₁, j₁⟩, h₁⟩ := Function.ne_iff.mp hb0
  obtain ⟨i, hai, hbi⟩ := h1 (col a j₀) (col_mem ha j₀) (fun h => h₀ (congrFun h i₀))
    (col b j₁) (col_mem hb j₁) (fun h => h₁ (congrFun h i₁))
  obtain ⟨j, haj, hbj⟩ := h2 (row a i) (row_mem ha i) (fun h => hai (congrFun h j₀))
    (row b i) (row_mem hb i) (fun h => hbi (congrFun h j₁))
  exact ⟨(i, j), haj, hbj⟩

end Lemmas

theorem criterion : claimCriterion := by
  intro ι _ _ C hC hI
  have hw := (intersecting ι C hC hI).1
  have hev := (intersecting ι C hC hI).2
  have hd := minDist_le_spanWeight hC
  have hu := uniform_reached hC (reached_of_intersecting hI)
  have key : max (dualOrder C) (spanWeight C) = minDist C ↔
      (spanWeight C = minDist C ∧ dualOrder C ≤ minDist C) := by omega
  refine ⟨⟨fun h => ?_, fun h ζ hζ => ?_⟩, by rw [hw]; exact key⟩
  · exact key.mp (hu.symm.trans (h _ fun _ _ => norm_one))
  · rw [hev (h.1.symm ▸ h.2) ζ hζ, h.1]

theorem tensorLaws : claimTensorLaws := by
  intro ι κ _ _ _ _ C₁ C₂ h1 h2
  exact ⟨le_antisymm (spanWeight_tensor_le C₁ C₂) (le_spanWeight_tensor h1 h2),
    le_antisymm (dualOrder_tensor C₁ C₂)
      (max_le (dualOrder_le_left h2) (dualOrder_le_right h1)), intersecting_tensor⟩

theorem tensorPhases : claimTensorPhases := by
  intro ι κ _ _ _ _ C₁ C₂ h1 h2 i1 i2
  obtain ⟨hs, hD, hI⟩ := tensorLaws ι κ C₁ C₂ h1 h2
  have h0 := tensorCode_ne_bot h1 h2
  have hR := reached_of_intersecting (hI i1 i2)
  obtain ⟨hw, hc, _⟩ := worstPhase (ι × κ) (tensorCode C₁ C₂) h0 hR
  refine ⟨by rw [hw, hs, hD], by rw [hc, hs, hD], fun hle ζ hζ => ?_⟩
  rw [everyPhase (ι × κ) (tensorCode C₁ C₂) h0 hR (by rw [hs, hD]; exact hle) ζ hζ, hs]

end Nightfall.SpanWeight
