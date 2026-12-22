import Nightfall.Phase
import Mathlib.Tactic.Linarith

namespace Nightfall.Recoverability

/-- Direction-independent two-sided comparison on a deleted neighborhood.
    This is the exact analytic estimate used to transport signal orders. -/
def ComparableNearZero (f g : ℝ → ℝ) : Prop :=
  ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ t, 0 < |t| → |t| < δ → c * f t ≤ g t ∧ g t ≤ C * f t

def PowerOrder (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ComparableNearZero (fun t => |t|^n) f

def ZeroGerm (f : ℝ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < |t| → |t| < δ → f t = 0

theorem comparable_trans {f g h : ℝ → ℝ}
    (hf : ComparableNearZero f g) (hg : ComparableNearZero g h) :
    ComparableNearZero f h := by
  obtain ⟨c,C,δ,hc,hC,hδ,hfg⟩ := hf
  obtain ⟨d,D,ε,hd,hD,hε,hgh⟩ := hg
  refine ⟨d*c,D*C,min δ ε,mul_pos hd hc,mul_pos hD hC,lt_min hδ hε,?_⟩
  intro t ht ht'
  have h1 := hfg t ht (lt_of_lt_of_le ht' (min_le_left _ _))
  have h2 := hgh t ht (lt_of_lt_of_le ht' (min_le_right _ _))
  constructor
  · calc
      d*c*f t = d*(c*f t) := mul_assoc _ _ _
      _ ≤ d*g t := mul_le_mul_of_nonneg_left h1.1 hd.le
      _ ≤ h t := h2.1
  · calc
      h t ≤ D*g t := h2.2
      _ ≤ D*(C*f t) := mul_le_mul_of_nonneg_left h1.2 hD.le
      _ = D*C*f t := (mul_assoc _ _ _).symm

theorem comparable_symm {f g : ℝ → ℝ} (h : ComparableNearZero f g) :
    ComparableNearZero g f := by
  obtain ⟨c,C,δ,hc,hC,hδ,h⟩ := h
  refine ⟨C⁻¹,c⁻¹,δ,inv_pos.mpr hC,inv_pos.mpr hc,hδ,?_⟩
  intro t ht ht'
  obtain ⟨hlo,hhi⟩ := h t ht ht'
  constructor
  · rw [inv_mul_eq_div,div_le_iff₀ hC]
    simpa [mul_comm] using hhi
  · rw [inv_mul_eq_div,le_div_iff₀ hc]
    simpa [mul_comm] using hlo

/-- Exact equality of the finite-order predicates under comparability. -/
theorem powerOrder_transfer {f g : ℝ → ℝ} (h : ComparableNearZero f g) (n : ℕ) :
    PowerOrder f n ↔ PowerOrder g n :=
  ⟨fun hf => comparable_trans hf h,fun hg => comparable_trans hg (comparable_symm h)⟩

theorem zeroGerm_transfer {f g : ℝ → ℝ} (h : ComparableNearZero f g) :
    ZeroGerm f ↔ ZeroGerm g := by
  have forward (f g : ℝ → ℝ) (h : ComparableNearZero f g) (hf : ZeroGerm f) : ZeroGerm g := by
    obtain ⟨c,C,δ,_,_,hδ,h⟩ := h
    obtain ⟨ε,hε,hf⟩ := hf
    refine ⟨min δ ε,lt_min hδ hε,?_⟩
    intro t ht ht'
    have eh := hf t ht (lt_of_lt_of_le ht' (min_le_right _ _))
    obtain ⟨hlo,hhi⟩ := h t ht (lt_of_lt_of_le ht' (min_le_left _ _))
    rw [eh,mul_zero] at hlo hhi
    linarith
  exact ⟨forward f g h,forward g f (comparable_symm h)⟩

/-- The normalized monodromy readout preserves exact group vanishing under
    a finite list of nonzero denominators. Identifying the readout with
    analytic continuation is a separate analytic statement. -/
theorem scaled_group_zero {I : Type*} (f q : I → ℝ) (hq : ∀ i, q i ≠ 0) :
    (∀ i, f i/q i = 0) ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i
    exact (div_eq_zero_iff.mp (h i)).resolve_right (hq i)
  · intro h i
    simp [h i]

end Nightfall.Recoverability
