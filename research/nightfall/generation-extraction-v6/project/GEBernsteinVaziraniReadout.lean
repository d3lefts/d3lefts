import GEBernsteinVaziraniEffect
import GEMixStage1

namespace Nightfall.GEv6.OneQuery
open Finset Nightfall.StructuralInformation.T2UniformParseval
open Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

theorem walsh_rows_orthogonal (t s : AddChar V ℂ) :
    (∑ a : V, sign t a * sign s a) =
      if t = s then (Fintype.card V : ℝ) else 0 := by
  by_cases h : t = s
  · subst t
    rw [if_pos rfl]
    simp_rw [Mix.sign_self_mul]
    simp
  · rw [if_neg h]
    obtain ⟨b,hb⟩ : ∃ b, t b ≠ s b := by
      by_contra! hh
      exact h (by ext a; exact hh a)
    have hb' : sign t b * sign s b = -1 := by
      rcases char_sign (fun a : V => binary_add_self_zero a) t b with ht | ht <;>
        rcases char_sign (fun a : V => binary_add_self_zero a) s b with hs | hs <;>
        simp [ht,hs,sign] at hb ⊢
    have hshift (a : V) :
        sign t (translateEquiv b a) * sign s (translateEquiv b a) =
          -(sign t a * sign s a) := by
      change sign t (b+a) * sign s (b+a) = _
      rw [← sign_mul (fun x : V => binary_add_self_zero x),
           ← sign_mul (fun x : V => binary_add_self_zero x)]
      calc
        _ = (sign t b * sign s b) * (sign t a * sign s a) := by ring
        _ = _ := by rw [hb',neg_one_mul]
    have hh := Equiv.sum_comp (translateEquiv b) (fun a => sign t a * sign s a)
    simp_rw [hshift, Finset.sum_neg_distrib] at hh
    linarith

def bvUniformWeight (_ : V) : ℝ := 1/(Fintype.card V : ℝ)
def bvPreparedInput (s : AddChar V ℂ) (a : V) : ℂ :=
  ((sign s a / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)

theorem walsh_recovers_original_secret (s t : AddChar V ℂ) :
    mapVec walshTransition (bvPreparedInput s) t = if t=s then 1 else 0 := by
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by dsimp [N]; positivity
  unfold mapVec
  have hh (a : V) : walshTransition t a * bvPreparedInput s a =
      ((sign t a * sign s a / N : ℝ) : ℂ) := by
    rw [walshTransition,bvPreparedInput,← Complex.ofReal_mul,div_mul_div_comm,
      ← sq, Real.sq_sqrt hN.le]
  simp_rw [hh]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, walsh_rows_orthogonal]
  by_cases h : t=s
  · rw [if_pos h, if_pos h]
    change (↑(N/N) : ℂ) = 1
    rw [div_self hN.ne', Complex.ofReal_one]
  · simp [h]

theorem walsh_acceptance_is_exact_bit (accepts : AddChar V ℂ → Bool) (s : AddChar V ℂ) :
    acceptance bvUniformWeight (compress walshTransition (acceptedWalshDiagonal accepts)) s =
      if accepts s then 1 else 0 := by
  let K := compress walshTransition (acceptedWalshDiagonal accepts)
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hv : acceptance bvUniformWeight K s = (qform K (bvPreparedInput s)).re := by
    change centeredAcceptance bvUniformWeight K s =
      (qform K (fun a : V => ((sign s a / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ))).re
    unfold centeredAcceptance
    rw [Mix.qform_real]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    change (((Real.sqrt ((1/N)*(1/N)) : ℝ) : ℂ)*K a b).re * sign s (a+b) =
      (sign s a / Real.sqrt N) * (sign s b / Real.sqrt N) * (K a b).re
    rw [← sign_mul (fun x : V => binary_add_self_zero x),
      Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_one]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    field_simp
    <;> ring
  rw [hv, qform_compress, walsh_transition_isometry, sub_self, mul_zero, add_zero,
    accepted_walsh_diagonal_qform]
  simp_rw [walsh_recovers_original_secret]
  rw [Finset.sum_eq_single s]
  · cases h : accepts s <;> simp [h]
  · intro t _ h
    simp [h]
  · simp

end
end Nightfall.GEv6.OneQuery
