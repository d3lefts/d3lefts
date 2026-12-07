import GSPBiasedXor

namespace Nightfall.GSP.RevisedCoding
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information
noncomputable section

theorem bias_entropy_half : entropyBits (biasMass (1/2)) = 1 := by
  unfold entropyBits Nightfall.GEv6.entropy
  rw [Fintype.sum_bool]
  change (Real.negMulLog (1/2) + Real.negMulLog (1 - (1/2 : ℝ))) / Real.log 2 = 1
  rw [show 1 - (1/2 : ℝ) = 1/2 by norm_num, Real.negMulLog, Real.log_div (by norm_num) (by norm_num),
    Real.log_one, zero_sub]
  have hp : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  <;> ring

theorem biased_xor_wyner_balanced :
    conditionalWyner parity (prodMass (fun _ : Fin 2 => biasMass (1/2))) / Real.log 2 = 1 := by
  rw [biased_xor_wyner _ (by norm_num) (by norm_num)]
  rw [show 2*(1/2:ℝ)*(1-1/2)=1/2 by norm_num, bias_entropy_half]
  norm_num

theorem biased_xor_wyner_closed_formula_tendsto :
    Filter.Tendsto
      (fun p : ℝ => 2 * entropyBits (biasMass p) -
        entropyBits (biasMass (2*p*(1-p)))) (nhds 0) (nhds 0) := by
  have hc : Continuous (fun p : ℝ => entropyBits (biasMass p)) := by
    unfold entropyBits Nightfall.GEv6.entropy
    simp only [Fintype.sum_bool,biasMass]
    exact (Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _
  have hp : Continuous (fun p : ℝ => 2*p*(1-p)) := by fun_prop
  have htwo : Continuous (fun _ : ℝ => (2 : ℝ)) := continuous_const
  have hh := (htwo.mul hc).sub (hc.comp hp)
  have ht : Filter.Tendsto (fun p : ℝ => 2 * entropyBits (biasMass p) -
        entropyBits (biasMass (2*p*(1-p)))) (nhds 0)
        (nhds (2 * entropyBits (biasMass 0) -
          entropyBits (biasMass (2*0*(1-0))))) := hh.continuousAt
  simpa [entropyBits,Nightfall.GEv6.entropy,Fintype.sum_bool,biasMass] using ht

/-- Without any distributional assumption, separate exact local labels
for XOR must distinguish both Boolean inputs on both nodes. -/
theorem parity_local_encoding_injective {L R : Type} (l : Bool → L) (r : Bool → R)
    (decode : L → R → Bool) (h : ∀ a b,decode (l a) (r b)=xor a b) :
    Function.Injective l ∧ Function.Injective r := by
  constructor
  · intro a b he
    have hh := h a false
    rw [he,h b false] at hh
    simpa using hh.symm
  · intro a b he
    have hh := h false a
    rw [he,h false b] at hh
    simpa using hh.symm

end
end Nightfall.GSP.RevisedCoding
