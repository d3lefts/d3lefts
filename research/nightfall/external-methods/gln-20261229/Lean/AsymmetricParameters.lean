import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open scoped BigOperators
namespace Nightfall.GLN

/-- Squared central binomial estimate, equivalent for n>0 to
centralBinom n / 4^n ≥ 1/(2√n). -/
theorem central_binomial_square_bound (n : ℕ) (hn : 1 ≤ n) :
    (16 : ℝ) ^ n ≤ 4 * (n : ℝ) * (Nat.centralBinom n : ℝ)^2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      norm_num [Nat.centralBinom]
    · have hn1 : 1 ≤ n := by omega
      have ih' := ih hn1
      have hrec : (n + 1 : ℝ) * (Nat.centralBinom (n+1) : ℝ) =
          2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      have hp : 0 < (n : ℝ)+1 := by positivity
      rw [pow_succ]
      push_cast
      apply (mul_le_mul_iff_right₀ hp).mp
      calc
        ((n : ℝ)+1)*((16 : ℝ)^n*16) ≤
          ((n : ℝ)+1)*((4*(n : ℝ)*(Nat.centralBinom n : ℝ)^2)*16) := by gcongr
        _ = 64*(n : ℝ)*((n : ℝ)+1)*(Nat.centralBinom n : ℝ)^2 := by ring
        _ ≤ 4*(2*(2*(n : ℝ)+1)*(Nat.centralBinom n : ℝ))^2 := by
          nlinarith [sq_nonneg (Nat.centralBinom n : ℝ)]
        _ = ((n : ℝ)+1)*(4*((n : ℝ)+1)*(Nat.centralBinom (n+1) : ℝ)^2) := by
          rw [← hrec]
          ring

theorem log_two_lt_seven_tenths : Real.log 2 < (7/10 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := (7/10 : ℝ)) (by norm_num) 4
  have h' : 2 < Real.exp (7/10 : ℝ) := by
    apply lt_of_lt_of_le _ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h'

theorem log_tangent_two (m : ℝ) (hm : 2 ≤ m) :
    Real.log m ≤ Real.log 2 + (m-2)/2 := by
  have hm' : 0 < m := by linarith
  have h := Real.log_le_sub_one_of_pos (x := m/2) (by positivity)
  rw [Real.log_div (ne_of_gt hm') (by norm_num)] at h
  linarith

theorem epsilon_conditions (m : ℝ) (hm : 2 ≤ m) :
    let ε := 1/(m^4+1)
    0 ≤ ε ∧ m^4*ε < 1 ∧ m^2*(m^2/2+ε) ≤ m^4 := by
  dsimp
  have hm0 : 0 ≤ m := by linarith
  have hm2 : 4 ≤ m^2 := by nlinarith
  have hM : 0 < m^4+1 := by positivity
  have hE : 1/(m^4+1) ≤ 1 := by
    apply (div_le_iff₀ hM).mpr
    nlinarith [sq_nonneg m, sq_nonneg (m^2)]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [mul_one_div]
    exact (div_lt_one hM).mpr (by linarith)
  · calc
      m^2*(m^2/2+1/(m^4+1)) ≤ m^2*(m^2/2+m^2/2) := by
        have hs : m^2/2+1/(m^4+1) ≤ m^2/2+m^2/2 := by linarith
        exact mul_le_mul_of_nonneg_left hs (sq_nonneg m)
      _ = m^4 := by ring

/-- Parameter inequality using the sharper central coefficient and the original
sin-concavity exponent 4, with direct scalar approximation (no factor-2 rounding). -/
theorem asymmetric_fourier_parameter (m d : ℝ) (hm : 2 ≤ m) (hd : 0 ≤ d)
    (hdm : d ≤ m) :
    let n := ⌊m^10⌋₊
    let ε := 1/(m^4+1)
    0 < n ∧ d * Real.log (2 * Real.sqrt (n : ℝ)) < 4 * ε^2 * (n : ℝ) := by
  dsimp
  have hm0 : 0 ≤ m := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hm10 : 1024 ≤ m^10 := by
    calc (1024 : ℝ) = 2^10 := by norm_num
       _ ≤ m^10 := by gcongr
  have hm4 : 16 ≤ m^4 := by
    calc (16 : ℝ) = 2^4 := by norm_num
       _ ≤ m^4 := by gcongr
  have hn : 0 < ⌊m^10⌋₊ := Nat.floor_pos.mpr (by linarith)
  let N : ℝ := (⌊m^10⌋₊ : ℕ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hNle : N ≤ m^10 := Nat.floor_le (by positivity)
  have hNlow : (1023/1024 : ℝ)*m^10 ≤ N := by
    have hfloor := Nat.lt_floor_add_one (m^10)
    change m^10 < N + 1 at hfloor
    linarith
  have hM : 0 < m^4+1 := by positivity
  have hMle : m^4+1 ≤ (17/16 : ℝ)*m^4 := by linarith
  have hNum : 3*m^2*(m^4+1)^2 ≤ 4*N := by
    calc
     3*m^2*(m^4+1)^2 ≤ 3*m^2*((17/16 : ℝ)*m^4)^2 := by gcongr
     _ = (867/256 : ℝ)*m^10 := by ring
     _ ≤ 4*((1023/1024 : ℝ)*m^10) := by
       nlinarith [show 0 ≤ m^10 by positivity]
     _ ≤ 4*N := by gcongr
  have hR : 3*m^2 ≤ 4*(1/(m^4+1))^2*N := by
    rw [div_pow, one_pow]
    have hDiv : 3*m^2 ≤ 4*N/(m^4+1)^2 := (le_div_iff₀ (sq_pos_of_pos hM)).mpr hNum
    -- division orientation rewritten explicitly
    calc
      3*m^2 ≤ 4*N/(m^4+1)^2 := hDiv
      _ = 4 * (1/(m^4+1)^2)*N := by ring
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ ⌊m^10⌋₊ by omega)
  have hlog0 : 0 ≤ Real.log (2*Real.sqrt N) := by
    apply Real.log_nonneg
    have hs : 1 ≤ Real.sqrt N := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hN1
    linarith
  have hlogN : Real.log N ≤ 10 * Real.log m := by
    calc
      Real.log N ≤ Real.log (m^10) := Real.log_le_log hN hNle
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlog : Real.log (2*Real.sqrt N) ≤ Real.log 2+5*Real.log m := by
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.sqrt_pos.2 hN)), Real.log_sqrt hN.le]
    linarith
  have hlin : Real.log 2+5*Real.log m < 3*m := by
    linarith [log_two_lt_seven_tenths, log_tangent_two m hm]
  refine ⟨hn, ?_⟩
  change d * Real.log (2*Real.sqrt N) < 4*(1/(m^4+1))^2*N
  calc
   d * Real.log (2*Real.sqrt N) ≤ m * Real.log (2*Real.sqrt N) := by gcongr
   _ ≤ m*(Real.log 2+5*Real.log m) := by gcongr
   _ < m*(3*m) := mul_lt_mul_of_pos_left hlin (by linarith)
   _ = 3*m^2 := by ring
   _ ≤ _ := hR

theorem log_two_lt_694 : Real.log 2 < (694/1000 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := (694/1000 : ℝ)) (by norm_num) 8
  have h' : 2 < Real.exp (694/1000 : ℝ) := by
    apply lt_of_lt_of_le _ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h'

theorem log_seven_thirds_lt_848 : Real.log (7/3 : ℝ) < (848/1000 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := (848/1000 : ℝ)) (by norm_num) 8
  have h' : (7/3 : ℝ) < Real.exp (848/1000 : ℝ) := by
    apply lt_of_lt_of_le _ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h'

theorem log_tangent_seven_thirds (m : ℝ) (hm : 2 ≤ m) :
    Real.log m ≤ Real.log (7/3 : ℝ) + (3/7)*(m-7/3) := by
  have hm' : 0 < m := by linarith
  have h := Real.log_le_sub_one_of_pos (x := m/(7/3)) (by positivity)
  rw [Real.log_div (ne_of_gt hm') (by norm_num)] at h
  linarith

/-- Exact parameter inequality with half-radius and improved Gaussian coefficient
A ≥ 3.12². This is precisely the asymmetric 4/10 parameter in the consolidation. -/
theorem asymmetric_fourier_parameter_half (m d A : ℝ) (hm : 2 ≤ m) (_hd : 0 ≤ d)
    (hdm : d ≤ m) (hA : (312/100 : ℝ)^2 ≤ A) :
    let n := ⌊m^10⌋₊
    let η := 1/(2*(m^4+1))
    0 < n ∧ d * Real.log (2 * Real.sqrt (n : ℝ)) < A * η^2 * (n : ℝ) := by
  dsimp
  have hm0 : 0 ≤ m := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hm10 : 1024 ≤ m^10 := by
    calc (1024 : ℝ) = 2^10 := by norm_num
       _ ≤ m^10 := by gcongr
  have hm4 : 16 ≤ m^4 := by
    calc (16 : ℝ) = 2^4 := by norm_num
       _ ≤ m^4 := by gcongr
  have hn : 0 < ⌊m^10⌋₊ := Nat.floor_pos.mpr (by linarith)
  let N : ℝ := (⌊m^10⌋₊ : ℕ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hNle : N ≤ m^10 := Nat.floor_le (by positivity)
  have hNlow : (1023/1024 : ℝ)*m^10 ≤ N := by
    have hfloor := Nat.lt_floor_add_one (m^10)
    change m^10 < N + 1 at hfloor
    linarith
  have hM : 0 < m^4+1 := by positivity
  have hMle : m^4+1 ≤ (17/16 : ℝ)*m^4 := by linarith
  have hden : 0 < (2*(m^4+1))^2 := by positivity
  have hNum : (43/20 : ℝ)*m^2*(2*(m^4+1))^2 ≤ A*N := by
    calc
     (43/20 : ℝ)*m^2*(2*(m^4+1))^2 ≤ (43/20 : ℝ)*m^2*(2*((17/16 : ℝ)*m^4))^2 := by gcongr
     _ = (12427/1280 : ℝ)*m^10 := by ring
     _ ≤ (312/100 : ℝ)^2*((1023/1024 : ℝ)*m^10) := by
       nlinarith [show 0 ≤ m^10 by positivity]
     _ ≤ A*N := by gcongr
  have hR : (43/20 : ℝ)*m^2 ≤ A*(1/(2*(m^4+1)))^2*N := by
    rw [div_pow, one_pow]
    have hDiv : (43/20 : ℝ)*m^2 ≤ A*N/(2*(m^4+1))^2 := (le_div_iff₀ hden).mpr hNum
    calc
      (43/20 : ℝ)*m^2 ≤ A*N/(2*(m^4+1))^2 := hDiv
      _ = A * (1/(2*(m^4+1))^2)*N := by ring
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ ⌊m^10⌋₊ by omega)
  have hlog0 : 0 ≤ Real.log (2*Real.sqrt N) := by
    apply Real.log_nonneg
    have hs : 1 ≤ Real.sqrt N := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hN1
    linarith
  have hlogN : Real.log N ≤ 10 * Real.log m := by
    calc
      Real.log N ≤ Real.log (m^10) := Real.log_le_log hN hNle
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlog : Real.log (2*Real.sqrt N) ≤ Real.log 2+5*Real.log m := by
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.sqrt_pos.2 hN)), Real.log_sqrt hN.le]
    linarith
  have hlin : Real.log 2+5*Real.log m < (43/20 : ℝ)*m := by
    linarith [log_two_lt_694, log_seven_thirds_lt_848, log_tangent_seven_thirds m hm]
  refine ⟨hn, ?_⟩
  change d * Real.log (2*Real.sqrt N) < A*(1/(2*(m^4+1)))^2*N
  calc
   d * Real.log (2*Real.sqrt N) ≤ m * Real.log (2*Real.sqrt N) := by gcongr
   _ ≤ m*(Real.log 2+5*Real.log m) := by gcongr
   _ < m*((43/20 : ℝ)*m) := mul_lt_mul_of_pos_left hlin (by linarith)
   _ = (43/20 : ℝ)*m^2 := by ring
   _ ≤ _ := hR
theorem margin_epsilon_conditions (m : ℝ) (hm : 2 ≤ m) :
    let ε := 1/(m^4+1/2)
    let η := 1/(2*(m^4+1))
    0 ≤ η ∧ 2*η < ε ∧ m^4*ε < 1 ∧ m^2*(m^2/2+ε) ≤ m^4 := by
  dsimp
  have hm2 : 4 ≤ m^2 := by nlinarith
  have hm4 : 16 ≤ m^4 := by nlinarith [sq_nonneg (m^2-4)]
  have hM : 0 < m^4+1/2 := by positivity
  have hM' : 0 < m^4+1 := by positivity
  have hE : 1/(m^4+1/2) ≤ 1 := (div_le_iff₀ hM).mpr (by linarith)
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [show 2*(1/(2*(m^4+1)))=1/(m^4+1) by field_simp]
    exact (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) hM' hM).mpr (by linarith)
  · rw [mul_one_div]
    exact (div_lt_one hM).mpr (by linarith)
  · calc
      m^2*(m^2/2+1/(m^4+1/2)) ≤ m^2*(m^2/2+m^2/2) := by
        have hs : m^2/2+1/(m^4+1/2) ≤ m^2/2+m^2/2 := by linarith
        exact mul_le_mul_of_nonneg_left hs (sq_nonneg m)
      _ = m^4 := by ring
#print axioms Nightfall.GLN.margin_epsilon_conditions
#print axioms Nightfall.GLN.asymmetric_fourier_parameter_half

#print axioms Nightfall.GLN.central_binomial_square_bound
#print axioms Nightfall.GLN.epsilon_conditions
#print axioms Nightfall.GLN.asymmetric_fourier_parameter
end Nightfall.GLN
