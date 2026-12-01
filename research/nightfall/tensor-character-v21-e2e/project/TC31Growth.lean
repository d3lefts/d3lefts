import TC31ProjectionExtras

namespace Nightfall.TC31
open Finset Polynomial
open Nightfall.TensorCharacterV12.Wave6
open Nightfall.TensorCharacterV21 (Binary)
noncomputable section
set_option maxHeartbeats 30000000

theorem chebAtTwo_recurrence (n : ℕ) :
    chebAtTwo (n+2)=4*chebAtTwo (n+1)-chebAtTwo n := by
  unfold chebAtTwo
  push_cast
  rw [Polynomial.Chebyshev.T_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  ring

theorem chebAtTwo_le_pow (n : ℕ) : chebAtTwo n≤(4:ℝ)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · norm_num [chebAtTwo]
    rcases n with _|n
    · norm_num [chebAtTwo]
    have h := ih (n+1) (by omega)
    have hn := chebAtTwo_nonneg n
    rw [chebAtTwo_recurrence]
    rw [show n+2=(n+1)+1 by omega,pow_succ]
    linarith

theorem normProduct_le_pow (B : ℝ) (hB : 0≤B) (n : ℕ) :
    normProduct B n≤(1+B)^n := by
  induction n with
  | zero => simp [normProduct]
  | succ n ih =>
    have hp : (2:ℝ)≤(2:ℝ)^(n+1) := by
      rw [show n+1=1+n by omega,pow_add,pow_one]
      have h := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=n)
      linarith
    have hd : 1≤(2:ℝ)^(n+1)-1 := by linarith
    have hf : normFactor B (n+1)≤1+B := by
      unfold normFactor
      have h := (div_le_iff₀ (by linarith : 0<(2:ℝ)^(n+1)-1)).2
        (show B≤B*((2:ℝ)^(n+1)-1) by nlinarith [mul_nonneg hB (sub_nonneg.mpr hd)])
      linarith
    have hf0 : 0≤normFactor B (n+1) := by
      unfold normFactor
      have h := div_nonneg hB (by linarith : 0≤(2:ℝ)^(n+1)-1)
      linarith
    rw [normProduct,pow_succ]
    exact mul_le_mul ih hf hf0 (by positivity)

theorem W31_growth (d : ℕ) : W31 d≤(12:ℝ)^(d*d) := by
  by_cases hd : d=0
  · subst d
    simp [W31,normProduct]
  have hC := chebAtTwo_nonneg d
  have h := chebAtTwo_le_pow d
  have h4 : (1:ℝ)≤4^d := one_le_pow₀ (by norm_num)
  have h3 : (3:ℝ)≤3^d := by
    have he : (3:ℝ)^1≤3^d := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using he
  have hb : 1+2*chebAtTwo d≤(12:ℝ)^d := by
    calc
      _≤3*(4:ℝ)^d := by linarith
      _≤3^d*(4:ℝ)^d := mul_le_mul_of_nonneg_right h3 (by positivity)
      _=_ := by rw [← mul_pow]; norm_num
  unfold W31
  calc
    _≤(1+2*chebAtTwo d)^d := normProduct_le_pow _ (by linarith) _
    _≤((12:ℝ)^d)^d := pow_le_pow_left₀ (by linarith) hb _
    _=_ := by rw [← pow_mul]

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

theorem projection_full_statement (a : I → P → Binary) (d : ℕ) (p : Coeff I)
    (hp : Degree p d) (hb : Bounded p 1) :
    Degree (filterProjection a d p) d ∧
    PrimitiveCoeffs a (filterProjection a d p) ∧
    (∀ chi : (P → Binary) → ℝ, codeEval a chi (filterProjection a d p)=codeEval a chi p) ∧
    filterProjection a d (filterProjection a d p)=filterProjection a d p ∧
    Bounded (filterProjection a d p) (W31 d) := by
  refine ⟨projection_degree a d d p hp,actual_projection_primitive a d p hp,
    fun chi => projection_code a d p chi,actual_projection_idempotent a d p hp,?_⟩
  simpa [W31] using concrete_projection_norm a d d p 1 (by norm_num) hp hb

theorem degree_zero_constant (p : Coeff I) (hp : Degree p 0) :
    ∀ x : I → Bool,ambientEval x p=p ∅ := by
  classical
  intro x
  change (∑ S : Finset I,p S*∏ i ∈ S,sign (x i))=p ∅
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    rw [hp S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)),zero_mul]
  · simp

end
end Nightfall.TC31
#print axioms Nightfall.TC31.W31_growth
#print axioms Nightfall.TC31.projection_full_statement
#print axioms Nightfall.TC31.degree_zero_constant
