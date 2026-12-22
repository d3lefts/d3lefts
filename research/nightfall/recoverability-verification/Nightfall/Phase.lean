import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Nightfall.Transfer

open scoped BigOperators
namespace Nightfall.Recoverability

/-- Cayley parametrization of a unit complex number, written in real
    coordinates. The denominator is strictly positive for real inputs. -/
noncomputable def cayley (w : ℝ) : ℂ :=
  ⟨(1-w^2)/(1+w^2), (2*w)/(1+w^2)⟩

theorem cayley_normSq (w : ℝ) : Complex.normSq (cayley w) = 1 := by
  have h : 0 < 1 + w^2 := by positivity
  rw [Complex.normSq_apply]
  change ((1-w^2)/(1+w^2)) * ((1-w^2)/(1+w^2)) +
    ((2*w)/(1+w^2)) * ((2*w)/(1+w^2)) = 1
  field_simp <;> ring

theorem cayley_one (w : ℝ) : cayley w = 1 ↔ w = 0 := by
  constructor
  · intro h
    have h' := congrArg Complex.im h
    change (2*w)/(1+w^2) = 0 at h'
    have hne : 1+w^2 ≠ 0 := by positivity
    rw [div_eq_zero_iff] at h'
    rcases h' with h' | h'
    · linarith
    · exact (hne h').elim
  · rintro rfl
    apply Complex.ext <;> simp [cayley]

/-- Product-factor phase (H+iG)/(H-iG), with both endpoint loci explicit. -/
noncomputable def endpointPhase (H G : ℝ) : ℂ :=
  ⟨(H^2-G^2)/(H^2+G^2), (2*H*G)/(H^2+G^2)⟩

theorem endpointPhase_normSq {H G : ℝ} (hn : H^2+G^2 ≠ 0) :
    Complex.normSq (endpointPhase H G) = 1 := by
  rw [Complex.normSq_apply]
  change ((H^2-G^2)/(H^2+G^2)) * ((H^2-G^2)/(H^2+G^2)) +
    ((2*H*G)/(H^2+G^2)) * ((2*H*G)/(H^2+G^2)) = 1
  field_simp <;> ring

theorem endpointPhase_mean_sq {H G : ℝ} (hn : H^2+G^2 ≠ 0) :
    Complex.normSq ((1 + endpointPhase H G) / 2) = H^2 / (H^2+G^2) := by
  rw [Complex.normSq_apply]
  have hr : ((1 + endpointPhase H G) / 2).re = H^2/(H^2+G^2) := by
    simp [endpointPhase, Complex.div_re, Complex.normSq_apply]
    field_simp <;> ring
  have hi : ((1 + endpointPhase H G) / 2).im = (H*G)/(H^2+G^2) := by
    simp [endpointPhase, Complex.div_im, Complex.normSq_apply]
    field_simp <;> ring
  rw [hr,hi]
  field_simp <;> ring

noncomputable def localNorm (H G : ℝ) : ℝ :=
  Real.sqrt (H^2 / (H^2+G^2))

theorem localNorm_bounds {H G : ℝ} (hn : 0 < H^2+G^2) :
    0 ≤ localNorm H G ∧ localNorm H G ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  unfold localNorm
  apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1)).mpr
  rw [div_le_iff₀ hn]
  nlinarith [sq_nonneg G]

theorem localNorm_zero {H G : ℝ} (hn : 0 < H^2+G^2) :
    localNorm H G = 0 ↔ H = 0 := by
  unfold localNorm
  have hpos : 0 ≤ H^2 / (H^2+G^2) := div_nonneg (sq_nonneg H) hn.le
  constructor
  · intro he
    have hs := Real.sq_sqrt hpos
    rw [he, zero_pow (by decide : (2:ℕ) ≠ 0)] at hs
    have h0 : H^2 = 0 := by
      have he' := (div_eq_iff hn.ne').mp hs.symm
      simpa using he'
    exact (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp h0
  · intro h
    simp [h]

theorem localNorm_one {H G : ℝ} (hn : 0 < H^2+G^2) :
    localNorm H G = 1 ↔ G = 0 := by
  unfold localNorm
  have hpos : 0 ≤ H^2 / (H^2+G^2) := div_nonneg (sq_nonneg H) hn.le
  constructor
  · intro he
    have hs := Real.sq_sqrt hpos
    rw [he, one_pow] at hs
    have he' := (div_eq_iff hn.ne').mp hs.symm
    nlinarith
  · intro hg
    subst G
    have hh : H^2 ≠ 0 := by simpa using hn.ne'
    simp [hh]

/-- Real-part and imaginary-part coefficient calculation for a two-character
    phase. Conditional readout coefficients have exactly these three norms. -/
noncomputable def twoCharacter (a : ℝ) (s t : ℝ) : ℂ :=
  ⟨a*s, Real.sqrt (1-a^2)*t⟩

theorem twoCharacter_normSq {a s t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : s^2 = 1) (ht : t^2 = 1) :
    Complex.normSq (twoCharacter a s t) = 1 := by
  have h : 0 ≤ 1-a^2 := by nlinarith
  rw [Complex.normSq_apply]
  change a*s*(a*s) + (Real.sqrt (1-a^2)*t)*(Real.sqrt (1-a^2)*t) = 1
  calc
    _ = a^2*s^2 + (Real.sqrt (1-a^2))^2*t^2 := by ring
    _ = 1 := by rw [hs, ht, Real.sq_sqrt h]; ring

/-- Elementary scalar perturbation bound. The proof intentionally treats
    every real input, including a signed cancellation or a vanishing input. -/
theorem bounded_fraction (x : ℝ) : |x/(1+x^2)| ≤ 1/2 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 1+x^2), div_le_iff₀ (by positivity)]
  have h := sq_nonneg (|x|-1)
  have hs : |x| ^ 2 = x^2 := sq_abs x
  nlinarith

theorem absorb_quadratic {c C M v : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hsmall : C*M ≤ c/2)
    (hlo : c*M-C*M^2 ≤ v) (hhi : v ≤ C*(M+M^2)) (hunit : M ≤ 1) :
    (c/2)*M ≤ v ∧ v ≤ (2*C)*M := by
  constructor
  · have h := mul_le_mul_of_nonneg_right hsmall hM
    nlinarith
  · have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hM hunit) hC
    nlinarith

end Nightfall.Recoverability
