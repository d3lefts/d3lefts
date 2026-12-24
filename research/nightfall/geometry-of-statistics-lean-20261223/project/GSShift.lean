import GSOps
import GSFourier

/-! The local terms of the parent Hamiltonian and the gap (Proposition 11.2, Theorem 11.4). -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Generic
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem word_add_self (g : Word κ) : g + g = 0 := by
  funext i
  exact z2_add_self _

theorem add_add_self (x g : Word κ) : x + g + g = x := by
  rw [add_assoc, word_add_self, add_zero]

theorem form_phShift (g : Word κ) (Δ : Word κ → ℂ) (u v : Word κ → ℂ) :
    form (phShift g Δ) u v = ∑ x, star (u (x + g)) * (Δ x * v x) := by
  unfold form phShift
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (x + g)]
  · rw [if_pos rfl, mul_assoc]
  · intro y _ hy
    rw [if_neg hy, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem form_rePart (U : Op κ) (u : Word κ → ℂ) :
    form (rePart U) u u = (form U u u + star (form U u u)) / 2 := by
  have h : star (form U u u) = ∑ x, ∑ y, star (u x) * star (U y x) * u y := by
    unfold form
    simp only [star_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul', star_mul', star_star]
    ring
  rw [h]
  unfold form rePart
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `⟨φ, (1 - s Re U) φ⟩` is half a sum of squares, for `s = ±1`. -/
theorem form_one_sub_shift (g : Word κ) {Δ : Word κ → ℂ} (hΔ : ∀ x, star (Δ x) * Δ x = 1)
    {s : ℝ} (hs : s * s = 1) (φ : Word κ → ℂ) :
    (form (1 - (s : ℂ) • rePart (phShift g Δ)) φ φ).re =
      (∑ x, Complex.normSq (φ (x + g) - s * (Δ x * φ x))) / 2 := by
  have hs' : (s : ℂ) * s = 1 := by exact_mod_cast hs
  have h1 : ∀ x, ((Complex.normSq (φ (x + g) - s * (Δ x * φ x)) : ℝ) : ℂ) =
      star (φ (x + g)) * φ (x + g) + star (φ x) * φ x -
        s * (star (φ (x + g)) * (Δ x * φ x) + star (star (φ (x + g)) * (Δ x * φ x))) := by
    intro x
    rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    simp only [star_sub, star_mul', star_star, star_real]
    linear_combination (star (φ x) * φ x * ((s : ℂ) * s)) * hΔ x + (star (φ x) * φ x) * hs'
  have h2 : ∑ x, star (φ (x + g)) * φ (x + g) = ∑ x, star (φ x) * φ x :=
    Equiv.sum_comp (Equiv.addRight g) (fun x => star (φ x) * φ x)
  have h3 : form (1 - (s : ℂ) • rePart (phShift g Δ)) φ φ =
      (((∑ x, Complex.normSq (φ (x + g) - s * (Δ x * φ x))) / 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_sum]
    simp only [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h2, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← star_sum, form_sub_op, form_smul_op, form_rePart,
      form_phShift, form_one]
    push_cast
    ring
  rw [h3, Complex.ofReal_re]

theorem hermitian_one_sub (g : Word κ) (Δ : Word κ → ℂ) (s : ℝ) (x y : Word κ) :
    (1 - (s : ℂ) • rePart (phShift g Δ)) x y =
      star ((1 - (s : ℂ) • rePart (phShift g Δ)) y x) := by
  have h1 : (1 : Op κ) x y = star ((1 : Op κ) y x) := by
    by_cases h : x = y
    · rw [h, Matrix.one_apply_eq, star_one]
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), star_zero]
  have h2 : ∀ U : Op κ, rePart U x y = star (rePart U y x) := by
    intro U
    simp only [rePart, star_div₀, star_add, star_star]
    rw [add_comm]
    congr 1
    simp
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, star_sub,
    ← h1, smul_eq_mul, smul_eq_mul, star_mul', ← h2, star_real]

theorem psd_one_sub_shift (g : Word κ) {Δ : Word κ → ℂ} (hΔ : ∀ x, star (Δ x) * Δ x = 1)
    {s : ℝ} (hs : s * s = 1) : psd (1 - (s : ℂ) • rePart (phShift g Δ)) := by
  refine psd_iff.mpr ⟨hermitian_one_sub g Δ s, fun φ => ?_⟩
  rw [form_one_sub_shift g hΔ hs]
  exact div_nonneg (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _) (by norm_num)

theorem effect_shift (g : Word κ) {Δ : Word κ → ℂ} (hΔ : ∀ x, star (Δ x) * Δ x = 1) :
    Effect ((1 / 2 : ℂ) • (1 - rePart (phShift g Δ))) := by
  have h1 := psd_smul (psd_one_sub_shift g hΔ (s := 1) (by norm_num))
    (c := 1 / 2) (by norm_num)
  have h2 := psd_smul (psd_one_sub_shift g hΔ (s := -1) (by norm_num))
    (c := 1 / 2) (by norm_num)
  push_cast at h1 h2
  rw [one_smul] at h1
  refine ⟨h1, ?_⟩
  have e : (1 : Op κ) - (1 / 2 : ℂ) • (1 - rePart (phShift g Δ)) =
      (1 / 2 : ℂ) • (1 - (-1 : ℂ) • rePart (phShift g Δ)) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact h2

/-- A diagonal operator. -/
def diagOp (d : Word κ → ℂ) : Op κ := fun x y => if x = y then d x else 0

theorem diagOp_same (d : Word κ → ℂ) (x : Word κ) : diagOp d x x = d x := if_pos rfl

theorem diagOp_ne (d : Word κ → ℂ) {x y : Word κ} (h : x ≠ y) : diagOp d x y = 0 := if_neg h

theorem form_diag (d : Word κ → ℂ) (φ : Word κ → ℂ) :
    form (diagOp d) φ φ = ∑ x, d x * (star (φ x) * φ x) := by
  unfold form
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [diagOp_same]
    ring
  · intro y _ hy
    rw [diagOp_ne d (Ne.symm hy), mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem psd_diag {d : Word κ → ℝ} (hd : ∀ x, 0 ≤ d x) :
    psd (diagOp fun x => ((d x : ℝ) : ℂ)) := by
  refine psd_iff.mpr ⟨fun x y => ?_, fun φ => ?_⟩
  · by_cases h : x = y
    · subst h
      rw [diagOp_same, star_real]
    · rw [diagOp_ne _ h, diagOp_ne _ (Ne.symm h), star_zero]
  · rw [form_diag, Complex.re_sum]
    refine Finset.sum_nonneg fun x _ => ?_
    rw [Complex.re_ofReal_mul, star_mul_self_re]
    exact mul_nonneg (hd x) (Complex.normSq_nonneg _)

theorem signChar_eq (v x : Word κ) : signChar v x = ((chr v x : ℝ) : ℂ) := by
  unfold signChar chr sgn
  split_ifs <;> simp

theorem checkTerm_eq (v : Word κ) :
    checkTerm v = diagOp fun x => (((1 - chr v x) / 2 : ℝ) : ℂ) := by
  ext x y
  simp only [checkTerm, checkOp, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  by_cases h : x = y
  · subst h
    rw [Matrix.one_apply_eq, if_pos rfl, diagOp_same, signChar_eq]
    push_cast
    ring
  · rw [Matrix.one_apply_ne h, if_neg h, diagOp_ne _ h]
    ring

theorem effect_check (v : Word κ) : Effect (checkTerm v) := by
  constructor
  · rw [checkTerm_eq]
    exact psd_diag fun x => by linarith [chr_le_one v x]
  · have e : (1 : Op κ) - checkTerm v = diagOp fun x => (((1 + chr v x) / 2 : ℝ) : ℂ) := by
      rw [checkTerm_eq]
      ext x y
      rw [Matrix.sub_apply]
      by_cases h : x = y
      · subst h
        rw [Matrix.one_apply_eq, diagOp_same, diagOp_same]
        push_cast
        ring
      · rw [Matrix.one_apply_ne h, diagOp_ne _ h, diagOp_ne _ h, sub_zero]
    rw [e]
    exact psd_diag fun x => by linarith [(abs_le.mp (abs_chr v x).le).1]

end Generic

theorem mul_star_of_norm' {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  norm_num

section Local
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A word on `A`, extended by zero. -/
def extend (A : Finset ι) (p : Word A) : Word ι := fun i => if h : i ∈ A then p ⟨i, h⟩ else 0

theorem extend_restrict {A : Finset ι} (x : Word ι) {i : ι} (hi : i ∈ A) :
    extend A (restrictWord A x) i = x i := by
  unfold extend
  rw [dif_pos hi]
  rfl

theorem shiftPhase_congr (C : Code ι) (ζ : Word ι → ℂ) (g : Word ι) {x y : Word ι}
    (h : ∀ i, g i ≠ 0 → x i = y i) : shiftPhase C ζ g x = shiftPhase C ζ g y := by
  unfold shiftPhase
  congr 1
  funext c
  refine propext (and_congr_right fun _ => ?_)
  exact forall_congr' fun i => ⟨fun h1 hi => (h1 hi).trans (h i hi),
    fun h1 hi => (h1 hi).trans (h i hi).symm⟩

theorem shiftPhase_unit {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {g : Word ι}
    (hg : g ∈ C) (x : Word ι) :
    star (shiftPhase C ζ g x) * shiftPhase C ζ g x = 1 := by
  classical
  have hn : ‖shiftPhase C ζ g x‖ = 1 := by
    unfold shiftPhase phaseOf
    split_ifs with h
    · have hc := h.choose_spec.1
      rw [norm_mul, norm_star, hζ _ hc, hζ _ (C.add_mem hc hg), one_mul]
    · exact norm_one
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
  norm_num

theorem shiftPhase_code {C : Code ι} {ζ : Word ι → ℂ} {g : Word ι} (hm : Meets C g)
    {c : Word ι} (hc : c ∈ C) : shiftPhase C ζ g c = ζ (c + g) * star (ζ c) := by
  classical
  have hex : ∃ c', c' ∈ C ∧ ∀ i, g i ≠ 0 → c' i = c i := ⟨c, hc, fun _ _ => rfl⟩
  have h1 : hex.choose = c := by
    obtain ⟨h2, h3⟩ := hex.choose_spec
    refine injOn_of_meets hm h2 hc ?_
    funext i
    exact h3 i ((mem_supp g i).mp i.2)
  unfold shiftPhase phaseOf
  rw [dif_pos hex, h1]

/-- A twisted shift is an operator on the support of `g`, tensored with the identity. -/
theorem twistedShift_lift (C : Code ι) (ζ : Word ι → ℂ) (g : Word ι) :
    twistedShift C ζ g = lift (diffSites g 0) (phShift (restrictWord (diffSites g 0) g)
      (fun p => shiftPhase C ζ g (extend (diffSites g 0) p))) := by
  ext y x
  by_cases h : outsideEq (diffSites g 0) y x
  · rw [lift_pos _ h]
    unfold twistedShift phShift
    have hiff : y = x + g ↔ restrictWord (diffSites g 0) y =
        restrictWord (diffSites g 0) x + restrictWord (diffSites g 0) g := by
      constructor
      · rintro rfl
        rfl
      · intro h1
        funext i
        by_cases hi : i ∈ diffSites g 0
        · exact congrFun h1 ⟨i, hi⟩
        · rw [Pi.add_apply, off_supp i hi, add_zero]
          exact h i hi
    by_cases hy : y = x + g
    · rw [if_pos hy, if_pos (hiff.mp hy)]
      exact shiftPhase_congr C ζ g fun i hi =>
        (extend_restrict x ((mem_supp g i).mpr hi)).symm
    · rw [if_neg hy, if_neg fun h1 => hy (hiff.mpr h1)]
  · rw [lift_neg _ h]
    refine if_neg fun hy => h fun i hi => ?_
    rw [hy, Pi.add_apply, off_supp i hi, add_zero]

theorem checkTerm_lift (v : Word ι) :
    checkTerm v = lift (diffSites v 0) (checkTerm (restrictWord (diffSites v 0) v)) := by
  rw [checkTerm_eq, checkTerm_eq]
  ext x y
  by_cases h : outsideEq (diffSites v 0) x y
  · rw [lift_pos _ h]
    by_cases hxy : x = y
    · subst hxy
      rw [diagOp_same, diagOp_same]
      congr 3
      unfold chr
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ (diffSites v 0))
        (fun i _ hi => by rw [off_supp i hi, zero_mul])]
      exact (Finset.sum_coe_sort (diffSites v 0) (fun i => v i * x i)).symm
    · rw [diagOp_ne _ hxy, diagOp_ne _ fun h1 => hxy (eq_of_restrict h h1)]
  · rw [lift_neg _ h, diagOp_ne]
    rintro rfl
    exact h fun _ _ => rfl

/-- The local effect behind a shift term. -/
noncomputable def shiftEffect (C : Code ι) (ζ : Word ι → ℂ) (g : Word ι) :
    Op (diffSites g 0) :=
  (1 / 2 : ℂ) • (1 - rePart (phShift (restrictWord (diffSites g 0) g)
    (fun p => shiftPhase C ζ g (extend (diffSites g 0) p))))

theorem shiftTerm_lift (C : Code ι) (ζ : Word ι → ℂ) (g : Word ι) :
    shiftTerm C ζ g = (2 : ℂ) • lift (diffSites g 0) (shiftEffect C ζ g) := by
  unfold shiftTerm shiftEffect
  rw [lift_smul, lift_sub, lift_one, lift_rePart, ← twistedShift_lift, smul_smul]
  norm_num

theorem effect_shiftEffect {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1)
    {g : Word ι} (hg : g ∈ C) : Effect (shiftEffect C ζ g) :=
  effect_shift _ fun _ => shiftPhase_unit hζ hg _

theorem amp_off {C : Code ι} (ζ : Word ι → ℂ) {x : Word ι} (hx : x ∉ C) :
    phaseAmplitude C ζ x = 0 := phaseAmplitude_off C ζ hx

theorem amp_shift {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {g : Word ι}
    (hg : g ∈ C) (hm : Meets C g) (x : Word ι) :
    shiftPhase C ζ g x * phaseAmplitude C ζ x = phaseAmplitude C ζ (x + g) := by
  by_cases hx : x ∈ C
  · have hx' := C.add_mem hx hg
    have h1 := mul_star_of_norm' (hζ x hx)
    rw [shiftPhase_code hm hx]
    simp only [phaseAmplitude, if_pos hx, if_pos hx']
    linear_combination (((Real.sqrt (2 ^ Module.finrank (ZMod 2) C) : ℝ) : ℂ)⁻¹ *
      ζ (x + g)) * h1
  · rw [amp_off ζ hx, amp_off ζ fun h => hx ((C.add_mem_iff_left hg).mp h), mul_zero]

theorem twisted_mulVec {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {g : Word ι}
    (hg : g ∈ C) (hm : Meets C g) :
    (twistedShift C ζ g).mulVec (phaseAmplitude C ζ) = phaseAmplitude C ζ := by
  funext y
  show ∑ x, twistedShift C ζ g y x * phaseAmplitude C ζ x = _
  rw [Finset.sum_eq_single (y + g)]
  · have h : y = y + g + g := (add_add_self y g).symm
    unfold twistedShift phShift
    rw [if_pos h, amp_shift hζ hg hm, add_add_self]
  · intro x _ hx
    unfold twistedShift phShift
    rw [if_neg fun h => hx (by rw [h, add_add_self]), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem check_mulVec {C : Code ι} (ζ : Word ι → ℂ) {v : Word ι} (hv : v ∈ dualCode C) :
    (checkOp v).mulVec (phaseAmplitude C ζ) = phaseAmplitude C ζ := by
  funext y
  show ∑ x, checkOp v y x * phaseAmplitude C ζ x = _
  rw [Finset.sum_eq_single y]
  · unfold checkOp
    rw [if_pos rfl, signChar_eq]
    by_cases hy : y ∈ C
    · rw [chr_dual hv hy, Complex.ofReal_one, one_mul]
    · rw [amp_off ζ hy, mul_zero]
  · intro x _ hx
    unfold checkOp
    rw [if_neg (Ne.symm hx), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Local

end Nightfall.GeometryOfStatistics
