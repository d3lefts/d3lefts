import DSPower

/-! The `[3,2,2]` code and its tensor powers. -/
namespace Nightfall.DistanceSaturation

open Nightfall.GBC

theorem mem_even (w : Word (Fin 3)) : w ∈ evenCode ↔ w 0 + w 1 + w 2 = 0 := Iff.rfl

theorem ne_zero_three {w : Word (Fin 3)} (hw : w ≠ 0) : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
  by_contra h
  push_neg at h
  apply hw
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem wt_three (w : Word (Fin 3)) : wt w = (if w 0 ≠ 0 then 1 else 0) +
    (if w 1 ≠ 0 then 1 else 0) + (if w 2 ≠ 0 then 1 else 0) := by
  rw [wt_eq_sum, Fin.sum_univ_three]

theorem even_wt {w : Word (Fin 3)} (hw : w ∈ evenCode) (h0 : w ≠ 0) : wt w = 2 := by
  rw [wt_three]
  convert even_weight (w 0) (w 1) (w 2) hw (ne_zero_three h0)

def w110 : Word (Fin 3) := ![1, 1, 0]
def w011 : Word (Fin 3) := ![0, 1, 1]

theorem w110_mem : w110 ∈ evenCode := by
  show (1 : ZMod 2) + 1 + 0 = 0
  rw [add_zero, one_add_one_zmod2]

theorem w011_mem : w011 ∈ evenCode := by
  show (0 : ZMod 2) + 1 + 1 = 0
  rw [zero_add, one_add_one_zmod2]

theorem w110_ne : w110 ≠ 0 := fun h => one_ne_zero (congrFun h 0 : (1 : ZMod 2) = 0)

theorem even_ne_bot : evenCode ≠ ⊥ := fun h =>
  w110_ne ((Submodule.mem_bot (ZMod 2)).mp (h ▸ w110_mem))

theorem even_minDist : minDist evenCode = 2 := by
  obtain ⟨g, hg, h0, hw⟩ := exists_minWord even_ne_bot
  rw [← hw]
  exact even_wt hg h0

theorem even_saturated : DistanceSaturated evenCode := by
  refine ⟨even_ne_bot, le_antisymm (Submodule.span_le.mpr fun w hw => hw.1) ?_, ?_⟩
  · intro w hw
    by_cases h0 : w = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨hw, h0, by rw [even_minDist]; exact even_wt hw h0⟩
  · intro g hg c hc hc0
    rcases even_meet _ _ _ _ _ _ hg.1 hc (ne_zero_three hg.2.1) (ne_zero_three hc0) with
      h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

theorem dualOrder_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Code ι) :
    dualOrder C ≤ Fintype.card ι :=
  Nat.sInf_le (le_antisymm (Submodule.span_le.mpr fun v hv => hv.1)
    fun v hv => Submodule.subset_span ⟨hv, Finset.card_le_univ _⟩)

theorem even_dual_wt {v : Word (Fin 3)} (hv : v ∈ dualCode evenCode) (h0 : v ≠ 0) :
    wt v = 3 := by
  have h1 := hv _ w110_mem
  have h2 := hv _ w011_mem
  rw [Fin.sum_univ_three] at h1 h2
  have e1 : v 0 + v 1 = 0 := by
    have h : v 0 * 1 + v 1 * 1 + v 2 * 0 = 0 := h1
    linear_combination h
  have e2 : v 1 + v 2 = 0 := by
    have h : v 0 * 0 + v 1 * 1 + v 2 * 1 = 0 := h2
    linear_combination h
  rw [wt_three]
  convert even_dual_weight (v 0) (v 1) (v 2) e1 e2 (ne_zero_three h0)

theorem even_dualOrder : dualOrder evenCode = 3 := by
  refine le_antisymm ((dualOrder_le_card evenCode).trans (by simp)) ?_
  by_contra hlt
  have hlt' : dualOrder evenCode < 3 := not_le.mp hlt
  have hone : (fun _ => 1 : Word (Fin 3)) ∈ dualCode evenCode := by
    intro c hc
    have h : c 0 + c 1 + c 2 = 0 := hc
    rw [Fin.sum_univ_three]
    linear_combination h
  rw [← dualOrder_spec evenCode] at hone
  have hle : Submodule.span (ZMod 2)
      {v | v ∈ dualCode evenCode ∧ wt v ≤ dualOrder evenCode} ≤ ⊥ := by
    refine Submodule.span_le.mpr fun v hv => ?_
    by_contra h0
    have h0' : v ≠ 0 := fun h => h0 (by rw [h]; exact Submodule.zero_mem _)
    have h3 := even_dual_wt hv.1 h0'
    have h4 := hv.2
    omega
  have h := (Submodule.mem_bot (ZMod 2)).mp (hle hone)
  exact one_ne_zero (congrFun h 0)

theorem evenCode_facts : claimEvenCode := by
  have hm : max (dualOrder evenCode) (minDist evenCode) = 3 := by
    rw [even_dualOrder, even_minDist]
    rfl
  exact ⟨even_saturated, even_minDist, even_dualOrder,
    (worstOrder_eq even_saturated).trans hm, (cliffordOrder_eq even_saturated).trans hm⟩

/-! ### The GBC code -/

/-- One tensor factor of a GBC row. -/
def baseRow (β : Fin 2) : Word (Fin 3) :=
  fun s => if s.val = 2 ∨ s.val = β.val then 1 else 0

theorem baseRow_mem (β : Fin 2) : baseRow β ∈ evenCode := by
  rw [mem_even]
  fin_cases β
  · simp [baseRow, one_add_one_zmod2]
  · simp [baseRow, one_add_one_zmod2]

theorem even_expand {w : Word (Fin 3)} (hw : w ∈ evenCode) (s : Fin 3) :
    w s = ∑ β : Fin 2, w β.castSucc * baseRow β s := by
  have h2 := even_last _ _ _ hw
  rw [Fin.sum_univ_two]
  fin_cases s
  · simp [baseRow]
  · simp [baseRow]
  · simpa [baseRow] using h2

/-- `evaluate` as a linear map. -/
def evalL (L : ℕ) : Secret L →ₗ[ZMod 2] Word (Site L) where
  toFun := evaluate L
  map_add' a b := by
    funext s
    simp only [evaluate, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' t a := by
    funext s
    simp only [evaluate, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
      RingHom.id_apply]

theorem range_evalL (L : ℕ) :
    LinearMap.range (evalL L) = piCode (fun _ : Fin L => evenCode) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    have e : evalL L a = ∑ b : SecretIndex L, a b • prodPi (fun j => baseRow (b j)) := by
      funext s
      rw [Finset.sum_apply]
      rfl
    rw [e]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, fun j => baseRow_mem (b j), rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨fun b => ∏ j, u j (b j).castSucc, ?_⟩
    funext s
    show ∑ b : SecretIndex L, (∏ j, u j (b j).castSucc) * ∏ j, baseRow (b j) (s j) =
      ∏ j, u j (s j)
    have h : ∀ j, u j (s j) = ∑ β : Fin 2, u j β.castSucc * baseRow β (s j) :=
      fun j => even_expand (hu j) (s j)
    rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun b _ => Finset.prod_mul_distrib.symm

theorem gbcCode : claimGBCCode := by
  intro L
  rw [← range_evalL]
  rfl

theorem evalL_injective (L : ℕ) : Function.Injective (evalL L) := by
  intro a a' h
  funext b
  have key : ∀ c : Secret L, evalL L c (fun j => (b j).castSucc) = c b := by
    intro c
    show ∑ b' : SecretIndex L, c b' * ∏ j, baseRow (b' j) (b j).castSucc = c b
    rw [Finset.sum_eq_single b]
    · rw [Finset.prod_eq_one, mul_one]
      intro j _
      simp [baseRow]
    · intro b' _ hb'
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hb'
      rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
      have h1 : (b j).val ≠ 2 := (b j).isLt.ne
      have h2 : (b j).val ≠ (b' j).val := fun h => hj (Fin.ext h.symm)
      simp [baseRow, h1, h2]
    · simp
  rw [← key a, ← key a', h]

theorem finrank_piEven (L : ℕ) :
    Module.finrank (ZMod 2) (piCode (fun _ : Fin L => evenCode)) = 2 ^ L := by
  rw [← range_evalL, LinearMap.finrank_range_of_inj (evalL_injective L),
    Module.finrank_fintype_fun_eq_card]
  simp

theorem pureState_eq (L : ℕ) (θ : Word (Site L) → ℝ) :
    pureState L θ = phaseMemory (piCode (fun _ : Fin L => evenCode))
      (fun x => Complex.exp (Complex.I * (θ x : ℂ))) := by
  have hmem : ∀ x : Word (Site L),
      x ∈ piCode (fun _ : Fin L => evenCode) ↔ x ∈ code L := by
    intro x
    rw [← gbcCode L]
    rfl
  have h : ∀ x, amplitude L θ x = phaseAmplitude (piCode (fun _ : Fin L => evenCode))
      (fun x => Complex.exp (Complex.I * (θ x : ℂ))) x := by
    intro x
    unfold amplitude phaseAmplitude
    rw [finrank_piEven]
    by_cases hx : x ∈ code L
    · rw [if_pos hx, if_pos ((hmem x).mpr hx)]
    · rw [if_neg hx, if_neg fun h => hx ((hmem x).mp h)]
  ext x y
  show amplitude L θ x * star (amplitude L θ y) = _
  rw [h x, h y]
  rfl

/-- For `L ≥ 2` every phase state on the GBC code has order exactly `2^L`. -/
theorem gbcPureOrder : claimGBCPureOrder := by
  intro L hL θ
  obtain ⟨hs, hd, hD⟩ := piSaturated L (fun _ => Fin 3) (fun _ => evenCode)
    (fun _ => even_saturated)
  have hd' : minDist (piCode (fun _ : Fin L => evenCode)) = 2 ^ L := by
    rw [hd]
    simp [even_minDist]
  have h4 : 4 ≤ 2 ^ L := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have hD' : dualOrder (piCode (fun _ : Fin L => evenCode)) ≤ 2 ^ L :=
    hD _ fun _ => by rw [even_dualOrder]; omega
  have hζ : ∀ c ∈ piCode (fun _ : Fin L => evenCode),
      ‖(fun x : Word (Site L) => Complex.exp (Complex.I * (θ x : ℂ))) c‖ = 1 := by
    intro c _
    show ‖Complex.exp (Complex.I * (θ c : ℂ))‖ = 1
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [pureState_eq]
  refine ⟨?_, fun j hj => not_uda_below_distance _ _ hs.nontrivial hζ (by rw [hd']; exact hj)⟩
  have h := uda_saturated hs _ hζ
  rwa [hd', max_eq_right hD'] at h

end Nightfall.DistanceSaturation
