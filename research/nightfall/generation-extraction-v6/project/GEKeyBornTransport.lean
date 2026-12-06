import GEKeyBornCovariance
import GEKeyBornEvent
import GEKeyAsymptotic

namespace Nightfall.GEv6.FullRank
open Matrix Filter Finset Nightfall.GEv6
open scoped MatrixOrder Kronecker ComplexOrder
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def HasPhysicalCorrelationCap (ρ : Sq (I × J)) (μ : ℝ) : Prop :=
  ∀ (X : Sq I) (Y : Sq J), jointTrace ρ X 1 = 0 → jointTrace ρ 1 Y = 0 →
    ‖jointTrace ρ X.conjTranspose Y‖ ≤ μ *
      Real.sqrt (localEnergy ρ (localLeft (J:=J)) X) *
      Real.sqrt (localEnergy ρ (localRight (I:=I)) Y)

variable [Nonempty I] [Nonempty J]

theorem born_binary_covariance_of_cap (ρ : Sq (I × J)) (hρ : ρ.PosDef)
    (ht : ρ.trace = 1) (μ : ℝ) (hm : 0 ≤ μ) (hcap : HasPhysicalCorrelationCap ρ μ)
    (E : Sq I) (F : Sq J)
    (he : E.PosSemidef) (hce : (1-E).PosSemidef)
    (hf : F.PosSemidef) (hcf : (1-F).PosSemidef)
    (p q : ℝ) (hp : jointTrace ρ E 1 = p) (hq : jointTrace ρ 1 F = q) :
    (jointTrace ρ E F).re - p*q ≤ μ *
      (Real.sqrt (p*(1-p)) * Real.sqrt (q*(1-q))) := by
  let X := E - (p : ℂ) • 1
  let Y := F - (q : ℂ) • 1
  obtain ⟨hmx,hmy⟩ := joint_trace_centered_means ρ ht E F p q hp hq
  have hbound := hcap X Y hmx hmy
  have hXh : X.conjTranspose = X := effect_center_adjoint E he.1 p
  rw [hXh] at hbound
  have hc : jointTrace ρ X Y = jointTrace ρ E F - (p : ℂ) * q :=
    joint_trace_centered_covariance ρ ht E F p q hp hq
  have hvX : localEnergy ρ (localLeft (J:=J)) X ≤ p*(1-p) := by
    unfold localEnergy
    rw [localLeft_norm_trace]
    exact born_effect_left_variance ρ hρ ht E he hce p hp
  have hvY : localEnergy ρ (localRight (I:=I)) Y ≤ q*(1-q) := by
    unfold localEnergy
    rw [localRight_norm_trace]
    exact born_effect_right_variance ρ hρ ht F hf hcf q hq
  have hh : (jointTrace ρ X Y).re = (jointTrace ρ E F).re - p*q := by
    rw [hc]
    simp [Complex.mul_re]
  rw [← hh]
  calc
    _ ≤ ‖jointTrace ρ X Y‖ := Complex.re_le_norm _
    _ ≤ _ := hbound
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt hvX) (Real.sqrt_le_sqrt hvY)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hm

theorem born_key_event_cap (ρ : Sq (I × J)) (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    (μ : ℝ) (hm : 0 ≤ μ) (hcap : HasPhysicalCorrelationCap ρ μ)
    {K : Type} [Fintype K] [DecidableEq K]
    (E : K → Sq I) (F : K → Sq J)
    (hE : ∀ k, (E k).PosSemidef) (hF : ∀ k, (F k).PosSemidef)
    (e : ∑ k, E k = 1) (f : ∑ k, F k = 1) (S : Finset K) :
    let T := keyEventOfLaw (bornKeyLaw ρ E F)
      (born_key_law_nonnegative ρ hρ E F hE hF)
      (born_key_law_normalized ρ ht E F e f) S
    T.covariance ≤ μ * Real.sqrt (T.left*(1-T.left) * (T.right*(1-T.right))) := by
  let T := keyEventOfLaw (bornKeyLaw ρ E F)
    (born_key_law_nonnegative ρ hρ E F hE hF)
    (born_key_law_normalized ρ ht E F e f) S
  obtain ⟨hp,hq,hh⟩ := born_key_event_statistics ρ hρ ht E F hE hF e f S
  obtain ⟨he,hce⟩ := key_coarsening_positive E hE e S
  obtain ⟨hf,hcf⟩ := key_coarsening_positive F hF f S
  have hX := born_binary_covariance_of_cap ρ hρ ht μ hm hcap _ _ he hce hf hcf
    T.left T.right hp hq
  change (jointTrace ρ (keyCoarsening E S) (keyCoarsening F S)).re = T.yesYes at hh
  rw [hh] at hX
  have hpos := born_key_law_nonnegative ρ hρ E F hE hF
  have hp01 : 0 ≤ T.left := add_nonneg (eventCell_nonneg _ hpos S true true) T.yesNo_nonneg
  have hno : 0 ≤ T.noNo := eventCell_nonneg _ hpos S false false
  have hp11 : T.left ≤ 1 := by
    have he := T.normalized
    unfold KeyEventTable.left
    linarith [T.noYes_nonneg]
  change T.covariance ≤ μ * Real.sqrt (T.left*(1-T.left) * (T.right*(1-T.right)))
  rw [Real.sqrt_mul (mul_nonneg hp01 (sub_nonneg.mpr hp11))]
  exact hX

end
end Nightfall.GEv6.FullRank
