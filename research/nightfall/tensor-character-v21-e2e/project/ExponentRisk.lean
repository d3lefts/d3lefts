import Theorem2

/-! Remaining quantitative endpoint for Theorem 2 and the squared-risk
terminal needed by Corollary 11. Same definitions and imports as tc21-dev.
Source candidate; do not claim a receipt before actual pinned replay. -/

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.FiberCount (Kbound)
set_option maxHeartbeats 20000000
noncomputable section

/-- A uniform polynomial envelope for the exact generic multiplicity constant.
A slightly looser degree-dependent constant is sufficient for the exponent. -/
theorem Kbound_poly (Q d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      (Kbound L Q d : ℝ) ≤ C * (L : ℝ)^(2*d-2) := by
  let e := 2*d-2
  let B := d*(Q+1)^e
  let C := 1 + (e+1)*(d+1)*B^d
  refine ⟨(C : ℝ), by positivity, ?_⟩
  intro L hL
  have hdp : 0 < d := by omega
  have hBp : 0 < B := by
    dsimp [B]
    positivity
  have hB : 1 ≤ B := by omega
  have hQ : (1 : ℝ) ≤ (Q+1 : ℕ) := by exact_mod_cast (show 1 ≤ Q+1 by omega)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hinner (j : ℕ) (hj : j ≤ e) :
      (∑ u ∈ Icc 1 d, (d*Q^j).choose u) ≤ (d+1)*B^d := by
    have hbase : d*Q^j ≤ B := by
      dsimp [B]
      apply Nat.mul_le_mul_left
      calc
        Q^j ≤ (Q+1)^j := by gcongr <;> omega
        _ ≤ (Q+1)^e := by
          exact_mod_cast (pow_le_pow_right₀ hQ hj)
    have hc : (Icc 1 d).card ≤ d+1 := by
      calc
        _ ≤ (range (d+1)).card := by
          apply Finset.card_le_card
          intro u hu
          exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hu).2; omega)
        _ = _ := Finset.card_range _
    calc
      _ ≤ ∑ u ∈ Icc 1 d, B^d := by
        apply Finset.sum_le_sum
        intro u hu
        have hu' := (Finset.mem_Icc.mp hu).2
        calc
          _ ≤ (d*Q^j)^u := Nat.choose_le_pow _ _
          _ ≤ B^u := by gcongr <;> assumption
          _ ≤ B^d := by
            have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
            exact_mod_cast (pow_le_pow_right₀ hBr hu')
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ hc
  have hsum : (∑ j ∈ range (min L e+1),
      L.choose j * ∑ u ∈ Icc 1 d, (d*Q^j).choose u) ≤
      ((e+1)*(d+1)*B^d)*L^e := by
    calc
      _ ≤ ∑ j ∈ range (min L e+1), L^e*((d+1)*B^d) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ e := by have := Finset.mem_range.mp hj; omega
        apply Nat.mul_le_mul _ (hinner j hj')
        calc
          L.choose j ≤ L^j := Nat.choose_le_pow _ _
          _ ≤ L^e := by exact_mod_cast (pow_le_pow_right₀ hLr hj')
      _ ≤ (e+1)*(L^e*((d+1)*B^d)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (min_le_right L e))
      _ = _ := by ring
  have hLp : 0 < L := by omega
  have hpowp : 0 < L^e := by positivity
  have hpow : 1 ≤ L^e := by omega
  have hnat : Kbound L Q d ≤ C*L^e := by
    unfold Kbound
    change max 1 (∑ j ∈ range (min L e+1),
      L.choose j * ∑ u ∈ Icc 1 d, (d*Q^j).choose u) ≤ C*L^e
    apply max_le
    · have hCp : 0 < C := by dsimp [C]; positivity
      have hprod : 0 < C*L^e := Nat.mul_pos hCp hpowp
      omega
    · apply hsum.trans
      dsimp [C]
      gcongr <;> omega
  exact_mod_cast hnat

theorem Wt_poly_all (Q d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      Wt d Q L ≤ C*(L : ℝ)^(d-2) := by
  by_cases hd : d ≤ 2
  · refine ⟨1, zero_le_one, fun L _ => ?_⟩
    rw [Wt_small d Q L hd, show d-2=0 by omega]
    simp
  · obtain ⟨C, hC⟩ := Wt_poly d Q (by omega)
    refine ⟨max C 1, by positivity, fun L hL => ?_⟩
    exact (hC L hL).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- The exact query numerator has the claimed depth exponent (including d=1). -/
theorem general_query_numerator_poly (Q d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      (Kbound L Q d : ℝ)*(2*(d : ℝ)^2*3^(d-1)*Wt d Q L)^2 ≤
        C*(L : ℝ)^(2*d-2+2*(d-2)) := by
  obtain ⟨Ck,hCk,hk⟩ := Kbound_poly Q d hd
  obtain ⟨Cw,hCw,hw⟩ := Wt_poly_all Q d
  let a : ℝ := 2*(d : ℝ)^2*3^(d-1)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨Ck*(a*Cw)^2, by positivity, ?_⟩
  intro L hL
  have hW : 0 ≤ Wt d Q L :=
    (show (0 : ℝ) ≤ 1 by norm_num).trans (Wabs_ge_one _ _ (Aop_nonneg d Q L))
  have hH : a*Wt d Q L ≤ (a*Cw)*(L : ℝ)^(d-2) := by
    calc
      a*Wt d Q L ≤ a*(Cw*(L : ℝ)^(d-2)) := mul_le_mul_of_nonneg_left (hw L hL) ha
      _ = _ := by ring
  change (Kbound L Q d : ℝ)*(a*Wt d Q L)^2 ≤ _
  calc
    _ ≤ (Ck*(L : ℝ)^(2*d-2))*((a*Cw)*(L : ℝ)^(d-2))^2 :=
      mul_le_mul (hk L hL) (pow_le_pow_left₀ (mul_nonneg ha hW) hH 2)
        (sq_nonneg _) (by positivity)
    _ = (Ck*(a*Cw)^2)*((L : ℝ)^(2*d-2)*((L : ℝ)^(d-2))^2) := by ring
    _ = _ := by
      rw [← pow_mul, ← pow_add]
      congr 2 <;> omega

end
end Nightfall.TC21

namespace Nightfall.TensorCharacterV21
open Finset
open Nightfall.TensorCharacterV12 (rootInfluence threshold_fiber_budget)
set_option maxHeartbeats 20000000

/-- Transcript identity, exported for the risk (rather than tail) terminal. -/
theorem risk_transcript_eval {I P : Type*} [DecidableEq I] [Fintype P]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (J : Finset I)
    (p : I → P → Binary) (s : P → Binary) :
    transcriptPolynomial A g J (fun i => secretSigns p s i.val) =
      frequencyEval (A.filter (fun S => S ⊆ J)) (fun S => ∑ i ∈ S,p i) g s := by
  classical
  unfold transcriptPolynomial frequencyEval
  apply Finset.sum_congr rfl
  intro S hS
  congr 1
  rw [← actual_walsh_model p s S]
  apply Finset.prod_congr rfl
  intro i hi
  have hJ := (Finset.mem_filter.mp hS).2 hi
  simp [hJ]

/-- Exact squared-risk terminal with the same query budget as Theorem 2.
The expectation is expressed as a sum divided by the number of secrets,
or equivalently the following unnormalized inequality. -/
theorem actual_threshold_risk {I P : Type*} [Fintype I] [DecidableEq I]
    [Fintype P] [DecidableEq P]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (p : I → P → Binary)
    (K : ℕ) (H r : ℝ) (hK : 0 < K) (hH : 0 < H) (hr : 0 < r)
    (hroot : (∑ i, rootInfluence A g i) ≤ H)
    (hfiber : ∀ v : P → Binary,
      (A.filter (fun S => (∑ i ∈ S,p i) = v)).card ≤ K) :
    ∃ J : Finset I, (J.card : ℝ) ≤ (K : ℝ)*H^2/r ∧
      (∑ s : P → Binary,
        (frequencyEval A (fun S => ∑ i ∈ S,p i) g s -
          transcriptPolynomial A g J (fun i => secretSigns p s i.val))^2) ≤
        (Fintype.card (P → Binary) : ℝ)*r := by
  classical
  obtain ⟨J,hJ,henergy⟩ := threshold_fiber_budget A g (fun S => ∑ i ∈ S,p i)
    K H r hK hH hr hroot hfiber
  refine ⟨J,hJ,?_⟩
  have hE (s : P → Binary) :
      frequencyEval A (fun S => ∑ i ∈ S,p i) g s -
        transcriptPolynomial A g J (fun i => secretSigns p s i.val) =
      frequencyEval (A.filter (fun S => ¬ S ⊆ J)) (fun S => ∑ i ∈ S,p i) g s := by
    rw [risk_transcript_eval]
    unfold frequencyEval
    have he := Finset.sum_filter_add_sum_filter_not A (fun S => S ⊆ J)
      (fun S => g S * binaryChar (pair s (∑ i ∈ S,p i)))
    linarith
  simp_rw [hE]
  rw [actual_frequency_parseval]
  exact mul_le_mul_of_nonneg_left henergy (by positivity)

end Nightfall.TensorCharacterV21

#print axioms Nightfall.TC21.Kbound_poly
#print axioms Nightfall.TC21.general_query_numerator_poly
#print axioms Nightfall.TensorCharacterV21.actual_threshold_risk
