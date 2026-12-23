import DSTensor

/-! The dual of a product code is spanned by dual words of the factors placed on
single rows and columns. -/
namespace Nightfall.DistanceSaturation

open Nightfall.GBC

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `u ⊗ e_j`. -/
def colEmb (j : κ) : Word ι →ₗ[ZMod 2] Word (ι × κ) where
  toFun u := fun p => if p.2 = j then u p.1 else 0
  map_add' a b := by
    funext p
    by_cases h : p.2 = j <;> simp [h]
  map_smul' t a := by
    funext p
    by_cases h : p.2 = j <;> simp [h]

/-- `e_i ⊗ v`. -/
def rowEmb (i : ι) : Word κ →ₗ[ZMod 2] Word (ι × κ) where
  toFun v := fun p => if p.1 = i then v p.2 else 0
  map_add' a b := by
    funext p
    by_cases h : p.1 = i <;> simp [h]
  map_smul' t a := by
    funext p
    by_cases h : p.1 = i <;> simp [h]

theorem colEmb_apply (j : κ) (u : Word ι) (p : ι × κ) :
    colEmb j u p = if p.2 = j then u p.1 else 0 := rfl

theorem rowEmb_apply (i : ι) (v : Word κ) (p : ι × κ) :
    rowEmb i v p = if p.1 = i then v p.2 else 0 := rfl

theorem wt_colEmb_le (j : κ) (u : Word ι) : wt (colEmb j u) ≤ wt u := by
  have h : diffSites (colEmb j u) 0 ⊆ (diffSites u 0).image (fun i => (i, j)) := by
    rintro ⟨i, j'⟩ hp
    have hne := (mem_supp _ _).mp hp
    rw [colEmb_apply] at hne
    by_cases hj : j' = j
    · subst hj
      exact Finset.mem_image.mpr ⟨i, (mem_supp _ _).mpr (by simpa using hne), rfl⟩
    · exact absurd (if_neg hj) hne
  exact (Finset.card_le_card h).trans Finset.card_image_le

theorem wt_rowEmb_le (i : ι) (v : Word κ) : wt (rowEmb i v) ≤ wt v := by
  have h : diffSites (rowEmb i v) 0 ⊆ (diffSites v 0).image (fun j => (i, j)) := by
    rintro ⟨i', j⟩ hp
    have hne := (mem_supp _ _).mp hp
    rw [rowEmb_apply] at hne
    by_cases hi : i' = i
    · subst hi
      exact Finset.mem_image.mpr ⟨j, (mem_supp _ _).mpr (by simpa using hne), rfl⟩
    · exact absurd (if_neg hi) hne
  exact (Finset.card_le_card h).trans Finset.card_image_le

theorem colEmb_dual {C₁ : Code ι} {C₂ : Code κ} (j : κ) {u : Word ι}
    (hu : u ∈ dualCode C₁) : colEmb j u ∈ dualCode (tensorCode C₁ C₂) := by
  intro c hc
  have h : ∑ i, u i * c (i, j) = 0 := hu (col c j) (col_mem hc j)
  rw [Fintype.sum_prod_type, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [colEmb_apply]

theorem rowEmb_dual {C₁ : Code ι} {C₂ : Code κ} (i : ι) {v : Word κ}
    (hv : v ∈ dualCode C₂) : rowEmb i v ∈ dualCode (tensorCode C₁ C₂) := by
  intro c hc
  have h : ∑ j, v j * c (i, j) = 0 := hv (row c i) (row_mem hc i)
  rw [Fintype.sum_prod_type_right, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [rowEmb_apply]

/-- `(C₁ ⊗ C₂)^⊥ = D₁ ⊗ F^κ + F^ι ⊗ D₂`, the inclusion that needs an argument:
split along a linear projection onto `C₂`. -/
theorem dual_decompose {C₁ : Code ι} {C₂ : Code κ} {w : Word (ι × κ)}
    (hw : w ∈ dualCode (tensorCode C₁ C₂)) :
    ∃ (a : κ → Word ι) (b : ι → Word κ), (∀ j, a j ∈ dualCode C₁) ∧
      (∀ i, b i ∈ dualCode C₂) ∧ w = ∑ j, colEmb j (a j) + ∑ i, rowEmb i (b i) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective C₂.subtype
    (Submodule.ker_subtype C₂)
  let q : κ → Word κ := fun j => (g (fun j' => if j = j' then 1 else 0) : Word κ)
  have hq : ∀ j, q j ∈ C₂ := fun j => (g _).2
  have hQ : ∀ v ∈ C₂, ∀ k, ∑ j, q j k * v j = v k := by
    intro v hv k
    have h1 : g v = ⟨v, hv⟩ := by
      have h := LinearMap.congr_fun hg ⟨v, hv⟩
      simpa using h
    have h2 : (C₂.subtype.comp g) v = v := by
      simp [h1]
    have h3 := LinearMap.pi_apply_eq_sum_univ (C₂.subtype.comp g) v
    rw [h2] at h3
    have h4 := congrFun h3 k
    rw [Finset.sum_apply] at h4
    rw [h4]
    refine Finset.sum_congr rfl fun j _ => ?_
    show q j k * v j = v j * q j k
    exact mul_comm _ _
  let a : κ → Word ι := fun j i => ∑ k, w (i, k) * q j k
  refine ⟨a, fun i j => w (i, j) - a j i, ?_, ?_, ?_⟩
  · intro j c hc
    have h := hw (prodWord c (q j)) (prodWord_mem hc (hq j))
    rw [Fintype.sum_prod_type] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (∑ k, w (i, k) * q j k) * c i = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    show w (i, k) * q j k * c i = w (i, k) * (c i * q j k)
    ring
  · intro i v hv
    show ∑ j, (w (i, j) - ∑ k, w (i, k) * q j k) * v j = 0
    have h : ∑ j, (∑ k, w (i, k) * q j k) * v j = ∑ k, w (i, k) * v k := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_assoc]
      rw [← Finset.mul_sum, hQ v hv k]
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [h, sub_self]
  · funext ⟨i, j⟩
    simp [Finset.sum_apply, colEmb_apply, rowEmb_apply]

theorem dualOrder_spec (C : Code ι) :
    Submodule.span (ZMod 2) {v | v ∈ dualCode C ∧ wt v ≤ dualOrder C} = dualCode C := by
  refine Nat.sInf_mem
    (s := {w | Submodule.span (ZMod 2) {v | v ∈ dualCode C ∧ wt v ≤ w} = dualCode C}) ?_
  refine ⟨Fintype.card ι, le_antisymm (Submodule.span_le.mpr fun v hv => hv.1) ?_⟩
  exact fun v hv => Submodule.subset_span ⟨hv, Finset.card_le_univ _⟩

theorem dualOrder_tensor (C₁ : Code ι) (C₂ : Code κ) :
    dualOrder (tensorCode C₁ C₂) ≤ max (dualOrder C₁) (dualOrder C₂) := by
  refine Nat.sInf_le (le_antisymm (Submodule.span_le.mpr fun v hv => hv.1) ?_)
  intro w hw
  obtain ⟨a, b, ha, hb, rfl⟩ := dual_decompose hw
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_)
    (Submodule.sum_mem _ fun i _ => ?_)
  · have hle : Submodule.span (ZMod 2) {v | v ∈ dualCode C₁ ∧ wt v ≤ dualOrder C₁} ≤
        (Submodule.span (ZMod 2) {v | v ∈ dualCode (tensorCode C₁ C₂) ∧
          wt v ≤ max (dualOrder C₁) (dualOrder C₂)}).comap (colEmb j) :=
      Submodule.span_le.mpr fun v hv => Submodule.subset_span
        ⟨colEmb_dual j hv.1, (wt_colEmb_le j v).trans (hv.2.trans (le_max_left _ _))⟩
    rw [dualOrder_spec] at hle
    exact hle (ha j)
  · have hle : Submodule.span (ZMod 2) {v | v ∈ dualCode C₂ ∧ wt v ≤ dualOrder C₂} ≤
        (Submodule.span (ZMod 2) {v | v ∈ dualCode (tensorCode C₁ C₂) ∧
          wt v ≤ max (dualOrder C₁) (dualOrder C₂)}).comap (rowEmb i) :=
      Submodule.span_le.mpr fun v hv => Submodule.subset_span
        ⟨rowEmb_dual i hv.1, (wt_rowEmb_le i v).trans (hv.2.trans (le_max_right _ _))⟩
    rw [dualOrder_spec] at hle
    exact hle (hb i)

end Nightfall.DistanceSaturation
