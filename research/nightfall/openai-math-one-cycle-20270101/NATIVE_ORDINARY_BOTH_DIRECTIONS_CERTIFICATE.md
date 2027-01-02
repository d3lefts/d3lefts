# Both directions of native log-log window separation

The actual ordinary (not squared) native Dedekind zero divisors have positive and negative complex-coordinate multiplicity excess proportional to log log U in every sufficiently high window of proportional width, when a genuine common-unramified prime-power coefficient differs and field degrees match. This is a native Lean 4.34.1 theorem, independently kernel-replayed (exit zero), with standard axioms only. It uses the preceding actual spectral certificate. Unequal-zeta to common-unramified discrepancy, global linear bound, and broader Artin/automorphic scope remain under formalization.

```lean
import NativeLoglogTheorem

noncomputable section
open NumberField Complex Filter
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Conductors
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.FieldWeilLevels.Xi
open Nightfall.V21.Native
open scoped Topology
namespace Nightfall.V21.Dedekind

/-- An actual unramified prime-power discrepancy forces actual short
    windows with order log log U excess multiplicity in each direction.
    Both directions have the same width, and multiplicities belong to
    the ordinary (unsquared) native completed Dedekind functions. -/
theorem native_loglog_both_excess_one_power
    (K L:IntermediateField ℚ Qbar) [NumberField K] [NumberField L]
    (hd:Module.finrank ℚ K=Module.finrank ℚ L)
    (ξK ξL:ℂ→ℂ) (hξK:(1:Hecke K).IsXi 1 0 ξK) (hξL:(1:Hecke L).IsXi 1 0 ξL)
    {p j:ℕ} (hp:p.Prime) (hj:0<j)
    (hK:inertia p≤K.fixingSubgroup) (hL:inertia p≤L.fixingSubgroup)
    (hneq:nativeDedekindLogCoeff K (p^j)≠nativeDedekindLogCoeff L (p^j)) :
    ∃ A>0, ∃ c>0, ∀ᶠ U:ℝ in atTop, ∃ WK WL:Finset ℂ,
      (∀ z∈WK, |z.im-U|<A*Real.log (Real.log U)) ∧
      (∀ z∈WL, |z.im-U|<A*Real.log (Real.log U)) ∧
      c*Real.log (Real.log U) ≤ ∑ z∈WK,
        max (((MeromorphicOn.divisor ξK Set.univ) z:ℝ)-((MeromorphicOn.divisor ξL Set.univ) z:ℝ)) 0 ∧
      c*Real.log (Real.log U) ≤ ∑ z∈WL,
        max (((MeromorphicOn.divisor ξL Set.univ) z:ℝ)-((MeromorphicOn.divisor ξK Set.univ) z:ℝ)) 0 := by
  obtain ⟨PK,hPK⟩ := native_power_big_menu K L hp hj hK hL hneq
  obtain ⟨PL,hPL⟩ := native_power_big_menu L K hp hj hL hK hneq.symm
  obtain ⟨AK,hAK,cK,hcK,hWK⟩ := native_loglog_excess_from_menu K L hd ξK ξL hξK hξL PK hPK
  obtain ⟨AL,hAL,cL,hcL,hWL⟩ := native_loglog_excess_from_menu L K hd.symm ξL ξK hξL hξK PL hPL
  refine ⟨max AK AL,lt_of_lt_of_le hAK (le_max_left _ _),min cK cL/2,
    by positivity,?_⟩
  filter_upwards [hWK,hWL,eventually_ge_atTop (Real.exp (Real.exp 1))] with U h1 h2 hU
  obtain ⟨WK,hWK,hck⟩ := h1
  obtain ⟨WL,hWL,hcl⟩ := h2
  have hlog : 0≤Real.log (Real.log U) := by
    have hh := Real.log_le_log (Real.exp_pos (Real.exp 1)) hU
    rw [Real.log_exp] at hh
    exact Real.log_nonneg ((Real.one_lt_exp_iff.mpr (by norm_num)).le.trans hh)
  have hfactor (z:ℂ) : max ((xiDivisor (normalizedNativeXi ξK) z:ℝ)-(xiDivisor (normalizedNativeXi ξL) z:ℝ)) 0 =
      2*max (((MeromorphicOn.divisor ξK Set.univ) z:ℝ)-((MeromorphicOn.divisor ξL Set.univ) z:ℝ)) 0 := by
    unfold xiDivisor
    rw [normalizedNativeXi_divisor K ξK hξK,normalizedNativeXi_divisor L ξL hξL]
    simp only [Function.locallyFinsuppWithin.coe_nsmul,Pi.smul_apply,nsmul_eq_mul,Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat]
    rw [← mul_sub,mul_max_of_nonneg _ _ (by norm_num : 0≤(2:ℝ)),mul_zero]
  have hfactor' (z:ℂ) : max ((xiDivisor (normalizedNativeXi ξL) z:ℝ)-(xiDivisor (normalizedNativeXi ξK) z:ℝ)) 0 =
      2*max (((MeromorphicOn.divisor ξL Set.univ) z:ℝ)-((MeromorphicOn.divisor ξK Set.univ) z:ℝ)) 0 := by
    unfold xiDivisor
    rw [normalizedNativeXi_divisor K ξK hξK,normalizedNativeXi_divisor L ξL hξL]
    simp only [Function.locallyFinsuppWithin.coe_nsmul,Pi.smul_apply,nsmul_eq_mul,Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat]
    rw [← mul_sub,mul_max_of_nonneg _ _ (by norm_num : 0≤(2:ℝ)),mul_zero]
  simp_rw [hfactor] at hck
  simp_rw [hfactor'] at hcl
  rw [← Finset.mul_sum] at hck hcl
  refine ⟨WK,WL,?_,?_,?_,?_⟩
  · exact fun z hz=>(hWK z hz).trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)
  · exact fun z hz=>(hWL z hz).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog)
  · have h := mul_le_mul_of_nonneg_right (min_le_left cK cL) hlog
    linarith
  · have h := mul_le_mul_of_nonneg_right (min_le_right cK cL) hlog
    linarith

#print axioms native_loglog_both_excess_one_power
end Nightfall.V21.Dedekind

```
