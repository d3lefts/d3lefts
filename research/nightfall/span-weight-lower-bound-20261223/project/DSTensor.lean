import DSBasic
import DSAux

/-! Theorem DS(c): product codes, their minimum words, and distance saturation. -/
namespace Nightfall.DistanceSaturation

open Nightfall.GBC

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def col (w : Word (ι × κ)) (j : κ) : Word ι := fun i => w (i, j)
def row (w : Word (ι × κ)) (i : ι) : Word κ := fun j => w (i, j)

theorem col_mem {C₁ : Code ι} {C₂ : Code κ} {w : Word (ι × κ)}
    (hw : w ∈ tensorCode C₁ C₂) (j : κ) : col w j ∈ C₁ := by
  have h : tensorCode C₁ C₂ ≤
      C₁.comap (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun i : ι => (i, j))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, v, _, rfl⟩
    have e : LinearMap.funLeft (ZMod 2) (ZMod 2) (fun i : ι => (i, j)) (prodWord u v) =
        v j • u := by
      funext i
      simp [LinearMap.funLeft_apply, prodWord, mul_comm]
    show LinearMap.funLeft (ZMod 2) (ZMod 2) (fun i : ι => (i, j)) (prodWord u v) ∈ C₁
    rw [e]
    exact C₁.smul_mem _ hu
  exact h hw

theorem row_mem {C₁ : Code ι} {C₂ : Code κ} {w : Word (ι × κ)}
    (hw : w ∈ tensorCode C₁ C₂) (i : ι) : row w i ∈ C₂ := by
  have h : tensorCode C₁ C₂ ≤
      C₂.comap (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun j : κ => (i, j))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, _, v, hv, rfl⟩
    have e : LinearMap.funLeft (ZMod 2) (ZMod 2) (fun j : κ => (i, j)) (prodWord u v) =
        u i • v := by
      funext j
      simp [LinearMap.funLeft_apply, prodWord]
    show LinearMap.funLeft (ZMod 2) (ZMod 2) (fun j : κ => (i, j)) (prodWord u v) ∈ C₂
    rw [e]
    exact C₂.smul_mem _ hv
  exact h hw

theorem wt_eq_sum (x : Word ι) : wt x = ∑ i, if x i ≠ 0 then 1 else 0 := by
  have h : diffSites x 0 = Finset.univ.filter (fun i => x i ≠ 0) := by
    ext i
    simp [diffSites]
  rw [wt, h, Finset.card_filter]

theorem wt_rows (w : Word (ι × κ)) : wt w = ∑ i, wt (row w i) := by
  simp only [wt_eq_sum, row]
  rw [Fintype.sum_prod_type]
  rfl

theorem wt_cols (w : Word (ι × κ)) : wt w = ∑ j, wt (col w j) := by
  simp only [wt_eq_sum, col]
  rw [Fintype.sum_prod_type_right]
  rfl

theorem wt_prodWord (u : Word ι) (v : Word κ) : wt (prodWord u v) = wt u * wt v := by
  have h : diffSites (prodWord u v) 0 = diffSites u 0 ×ˢ diffSites v 0 := by
    ext ⟨i, j⟩
    simp [diffSites, prodWord]
  rw [wt, h, Finset.card_product]
  rfl

/-- At least `a` nonzero values, each at least `b`. -/
theorem sum_bound (n : ι → ℕ) (a b : ℕ) (hb : 0 < b) (hn : ∀ i, n i ≠ 0 → b ≤ n i)
    (ha : a ≤ (Finset.univ.filter (fun i => n i ≠ 0)).card) :
    a * b ≤ ∑ i, n i ∧ (∑ i, n i = a * b →
      (Finset.univ.filter (fun i => n i ≠ 0)).card = a ∧ ∀ i, n i ≠ 0 → n i = b) := by
  have hs : ∑ i ∈ Finset.univ.filter (fun i => n i ≠ 0), n i = ∑ i, n i :=
    Finset.sum_filter_ne_zero _
  have hle : ∀ i ∈ Finset.univ.filter (fun i => n i ≠ 0), b ≤ n i :=
    fun i hi => hn i (Finset.mem_filter.mp hi).2
  have h1 : (Finset.univ.filter (fun i => n i ≠ 0)).card * b ≤ ∑ i, n i := by
    rw [← hs, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hle
  refine ⟨(Nat.mul_le_mul_right b ha).trans h1, fun he => ?_⟩
  have hc : (Finset.univ.filter (fun i => n i ≠ 0)).card = a :=
    le_antisymm (Nat.le_of_mul_le_mul_right (h1.trans he.le) hb) ha
  refine ⟨hc, fun i hi => ?_⟩
  have hsum : ∑ _i ∈ Finset.univ.filter (fun i => n i ≠ 0), b =
      ∑ i ∈ Finset.univ.filter (fun i => n i ≠ 0), n i := by
    rw [hs, he, Finset.sum_const, hc, smul_eq_mul]
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).symm

/-- Row count: a nonzero word with columns in `C₁` and rows in `C₂`. -/
theorem rows_bound {C₁ : Code ι} {C₂ : Code κ} (h2 : C₂ ≠ ⊥) (w : Word (ι × κ))
    (hcol : ∀ j, col w j ∈ C₁) (hrow : ∀ i, row w i ∈ C₂) (hw : w ≠ 0) :
    minDist C₁ * minDist C₂ ≤ wt w ∧ (wt w = minDist C₁ * minDist C₂ →
      (Finset.univ.filter (fun i => wt (row w i) ≠ 0)).card = minDist C₁ ∧
      ∀ i, wt (row w i) ≠ 0 → wt (row w i) = minDist C₂) := by
  rw [wt_rows w]
  refine sum_bound (fun i => wt (row w i)) _ _ (minDist_pos h2)
    (fun i hi => minDist_le (hrow i) (ne_zero_of_wt hi)) ?_
  obtain ⟨⟨i₀, j₀⟩, h0⟩ := Function.ne_iff.mp hw
  have hc0 : col w j₀ ≠ 0 := fun h => h0 (congrFun h i₀)
  refine (minDist_le (hcol j₀) hc0).trans (Finset.card_le_card fun i hi => ?_)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
  have hi' : w (i, j₀) ≠ 0 := (mem_supp _ i).mp hi
  exact (wt_pos (fun h => hi' (congrFun h j₀))).ne'

/-- Column count, by transposing. -/
theorem cols_bound {C₁ : Code ι} {C₂ : Code κ} (h1 : C₁ ≠ ⊥) (w : Word (ι × κ))
    (hcol : ∀ j, col w j ∈ C₁) (hrow : ∀ i, row w i ∈ C₂) (hw : w ≠ 0)
    (he : wt w = minDist C₁ * minDist C₂) :
    (Finset.univ.filter (fun j => wt (col w j) ≠ 0)).card = minDist C₂ ∧
      ∀ j, wt (col w j) ≠ 0 → wt (col w j) = minDist C₁ := by
  let w' : Word (κ × ι) := fun p => w (p.2, p.1)
  have hw' : w' ≠ 0 := by
    intro h
    apply hw
    funext ⟨i, j⟩
    exact congrFun h (j, i)
  have hwt : wt w' = wt w := by
    rw [wt_rows w', wt_cols w]
    rfl
  exact (rows_bound (C₁ := C₂) (C₂ := C₁) h1 w' hrow hcol hw').2
    (by rw [hwt, he, mul_comm])

theorem minWord_factor {C₁ : Code ι} {C₂ : Code κ} (h1 : C₁ ≠ ⊥) (h2 : C₂ ≠ ⊥)
    {w : Word (ι × κ)} (hw : w ∈ tensorCode C₁ C₂) (hw0 : w ≠ 0)
    (he : wt w = minDist C₁ * minDist C₂) :
    ∃ u v, IsMinWord C₁ u ∧ IsMinWord C₂ v ∧ prodWord u v = w := by
  obtain ⟨_, hR⟩ := rows_bound h2 w (col_mem hw) (row_mem hw) hw0
  obtain ⟨_, hrw⟩ := hR he
  obtain ⟨hS, hcw⟩ := cols_bound h1 w (col_mem hw) (row_mem hw) hw0 he
  have hrow : ∀ i j, w (i, j) ≠ 0 → wt (row w i) ≠ 0 :=
    fun i j h => (wt_pos (fun h' => h (congrFun h' j))).ne'
  have hcol : ∀ i j, w (i, j) ≠ 0 → wt (col w j) ≠ 0 :=
    fun i j h => (wt_pos (fun h' => h (congrFun h' i))).ne'
  have hfull : ∀ i j, wt (row w i) ≠ 0 → wt (col w j) ≠ 0 → w (i, j) ≠ 0 := by
    intro i j hi hj
    have hsub : diffSites (row w i) 0 ⊆
        Finset.univ.filter (fun j => wt (col w j) ≠ 0) := by
      intro j' hj'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol i j' ((mem_supp (row w i) j').mp hj')⟩
    have hcard : (Finset.univ.filter (fun j => wt (col w j) ≠ 0)).card ≤
        (diffSites (row w i) 0).card := by
      rw [hS]
      exact (hrw i hi).ge
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hj' : j ∈ diffSites (row w i) 0 := by
      rw [heq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    exact (mem_supp (row w i) j).mp hj'
  obtain ⟨⟨i₀, j₀⟩, h0⟩ := Function.ne_iff.mp hw0
  have hi0 := hrow i₀ j₀ h0
  have hj0 := hcol i₀ j₀ h0
  refine ⟨col w j₀, row w i₀, ⟨col_mem hw j₀, ne_zero_of_wt hj0, hcw j₀ hj0⟩,
    ⟨row_mem hw i₀, ne_zero_of_wt hi0, hrw i₀ hi0⟩, ?_⟩
  funext ⟨i, j⟩
  show w (i, j₀) * w (i₀, j) = w (i, j)
  by_cases h : w (i, j) = 0
  · rw [h]
    by_contra hne
    have hl : w (i, j₀) ≠ 0 := left_ne_zero_of_mul hne
    have hr : w (i₀, j) ≠ 0 := right_ne_zero_of_mul hne
    exact hfull i j (hrow i j₀ hl) (hcol i₀ j hr) h
  · rw [zmod2_eq_one _ h, zmod2_eq_one _ (hfull i j₀ (hrow i j h) hj0),
      zmod2_eq_one _ (hfull i₀ j hi0 (hcol i j h)), mul_one]

theorem prodWord_mem {C₁ : Code ι} {C₂ : Code κ} {u : Word ι} {v : Word κ}
    (hu : u ∈ C₁) (hv : v ∈ C₂) : prodWord u v ∈ tensorCode C₁ C₂ :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

theorem prodWord_ne_zero {u : Word ι} {v : Word κ} (hu : u ≠ 0) (hv : v ≠ 0) :
    prodWord u v ≠ 0 := by
  apply ne_zero_of_wt
  rw [wt_prodWord]
  exact (Nat.mul_pos (wt_pos hu) (wt_pos hv)).ne'

theorem tensorCode_ne_bot {C₁ : Code ι} {C₂ : Code κ} (h1 : C₁ ≠ ⊥) (h2 : C₂ ≠ ⊥) :
    tensorCode C₁ C₂ ≠ ⊥ := by
  obtain ⟨u, hu, hu0, _⟩ := exists_minWord h1
  obtain ⟨v, hv, hv0, _⟩ := exists_minWord h2
  exact fun h => prodWord_ne_zero hu0 hv0
    ((Submodule.mem_bot (ZMod 2)).mp (h ▸ prodWord_mem hu hv))

theorem minDist_tensor {C₁ : Code ι} {C₂ : Code κ} (h1 : C₁ ≠ ⊥) (h2 : C₂ ≠ ⊥) :
    minDist (tensorCode C₁ C₂) = minDist C₁ * minDist C₂ := by
  apply le_antisymm
  · obtain ⟨u, hu, hu0, hwu⟩ := exists_minWord h1
    obtain ⟨v, hv, hv0, hwv⟩ := exists_minWord h2
    rw [← hwu, ← hwv, ← wt_prodWord]
    exact minDist_le (prodWord_mem hu hv) (prodWord_ne_zero hu0 hv0)
  · obtain ⟨w, hw, hw0, hwt⟩ := exists_minWord (tensorCode_ne_bot h1 h2)
    rw [← hwt]
    exact (rows_bound h2 w (col_mem hw) (row_mem hw) hw0).1

theorem isMinWord_prod {C₁ : Code ι} {C₂ : Code κ} (h1 : C₁ ≠ ⊥) (h2 : C₂ ≠ ⊥)
    {u : Word ι} {v : Word κ} (hu : IsMinWord C₁ u) (hv : IsMinWord C₂ v) :
    IsMinWord (tensorCode C₁ C₂) (prodWord u v) :=
  ⟨prodWord_mem hu.1 hv.1, prodWord_ne_zero hu.2.1 hv.2.1, by
    rw [wt_prodWord, minDist_tensor h1 h2, hu.2.2, hv.2.2]⟩

theorem isMinWord_tensor_iff {C₁ : Code ι} {C₂ : Code κ} (h1 : C₁ ≠ ⊥) (h2 : C₂ ≠ ⊥)
    (w : Word (ι × κ)) : IsMinWord (tensorCode C₁ C₂) w ↔
      ∃ u v, IsMinWord C₁ u ∧ IsMinWord C₂ v ∧ prodWord u v = w := by
  constructor
  · rintro ⟨hw, hw0, hwt⟩
    exact minWord_factor h1 h2 hw hw0 (hwt.trans (minDist_tensor h1 h2))
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact isMinWord_prod h1 h2 hu hv

/-- `u ⊗ v` as a bilinear map. -/
def prodL : Word ι →ₗ[ZMod 2] Word κ →ₗ[ZMod 2] Word (ι × κ) :=
  LinearMap.mk₂ (ZMod 2) prodWord
    (fun a b v => by funext p; simp [prodWord, add_mul])
    (fun t a v => by funext p; simp [prodWord, mul_assoc])
    (fun a v v' => by funext p; simp [prodWord, mul_add])
    (fun t a v => by funext p; simp [prodWord, mul_left_comm])

theorem saturated_tensor {C₁ : Code ι} {C₂ : Code κ} (h1 : DistanceSaturated C₁)
    (h2 : DistanceSaturated C₂) : DistanceSaturated (tensorCode C₁ C₂) := by
  refine ⟨tensorCode_ne_bot h1.nontrivial h2.nontrivial, ?_, ?_⟩
  · apply le_antisymm
    · exact Submodule.span_le.mpr fun w hw => hw.1
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, hu, v, hv, rfl⟩
      have step1 : ∀ v', IsMinWord C₂ v' → ∀ u' ∈ C₁, prodWord u' v' ∈
          Submodule.span (ZMod 2) {c | IsMinWord (tensorCode C₁ C₂) c} := by
        intro v' hv' u' hu'
        have hle : Submodule.span (ZMod 2) {c | IsMinWord C₁ c} ≤
            (Submodule.span (ZMod 2) {c | IsMinWord (tensorCode C₁ C₂) c}).comap
              ((prodL (ι := ι) (κ := κ)).flip v') :=
          Submodule.span_le.mpr fun a ha => Submodule.subset_span
            (isMinWord_prod h1.nontrivial h2.nontrivial ha hv')
        rw [h1.minWords_span] at hle
        exact hle hu'
      have hle : Submodule.span (ZMod 2) {c | IsMinWord C₂ c} ≤
          (Submodule.span (ZMod 2) {c | IsMinWord (tensorCode C₁ C₂) c}).comap
            (prodL (ι := ι) (κ := κ) u) :=
        Submodule.span_le.mpr fun b hb => step1 b hb u hu
      rw [h2.minWords_span] at hle
      exact hle hv
  · intro g hg w hw hw0
    obtain ⟨u, v, hu, hv, rfl⟩ :=
      (isMinWord_tensor_iff h1.nontrivial h2.nontrivial g).mp hg
    obtain ⟨⟨i₀, j₀⟩, h0⟩ := Function.ne_iff.mp hw0
    obtain ⟨i, hui, hwi⟩ := h1.minWords_meet u hu (col w j₀) (col_mem hw j₀)
      (fun h => h0 (congrFun h i₀))
    obtain ⟨j, hvj, hwj⟩ := h2.minWords_meet v hv (row w i) (row_mem hw i)
      (fun h => hwi (congrFun h j₀))
    exact ⟨(i, j), mul_ne_zero hui hvj, hwj⟩

end Nightfall.DistanceSaturation
