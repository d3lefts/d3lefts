import RobustWyner
import FinalSimulation
import Mathlib.Analysis.SpecificLimits.Normed

namespace Nightfall.TC21
open Finset Real
open Nightfall.StructuralInformation.PaperVITensorTerminal
open Nightfall.SynthesisWynerEntropy (Recovery)
open Nightfall.TensorCharacterV12.RobustGeometry (hd)
open Nightfall.Route1Polylog (wynerGen)
open Nightfall.ProductSpace.Transfer (prodMass)
set_option maxHeartbeats 30000000
noncomputable section

def tensorGap (n b r : ℕ) (α : ℝ) : ℝ :=
  (2:ℝ)^n-(b:ℝ)*r*(3/2:ℝ)^n/(1-2*α)

theorem tensor_list_ratio (n b r t : ℕ) (α : ℝ)
    (hα : 0≤α) (hα' : α<1/2) (ht : (t:ℝ)≤α*(2:ℝ)^n) :
    let M : ℝ := ((2^(2^n):ℕ):ℝ)
    let Λ := listCap (2^(2^n)) (3^n) (2^n) t b r
    (2:ℝ)^(max 0 (tensorGap n b r α))≤M/Λ := by
  dsimp
  have hpow : 0<(2:ℝ)^n := by positivity
  have hd : 0<(2:ℝ)^n-2*t := by nlinarith
  have hden : 0<1-2*α := by linarith
  have hden' : (1-2*α)*(2:ℝ)^n≤(2:ℝ)^n-2*t := by nlinarith
  have ht' : 2*t<2^n := by
    have hh : (2:ℝ)*t < 2^n := by linarith
    exact_mod_cast hh
  let A := (b:ℝ)*r*(3/2:ℝ)^n/(1-2*α)
  let a := (r:ℝ)*b*(3:ℝ)^n/((2:ℝ)^n-2*t)
  have ha : a≤A := by
    calc
      _≤(r:ℝ)*b*(3:ℝ)^n/((1-2*α)*(2:ℝ)^n) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hden hpow) hden'
      _=_ := by
        dsimp [A]
        rw [div_pow]
        field_simp [hden.ne', hpow.ne'] <;> ring
  let M : ℝ := ((2^(2^n):ℕ):ℝ)
  let Λ := listCap (2^(2^n)) (3^n) (2^n) t b r
  have hMnat : 1 ≤ (2:ℕ)^(2^n) := by
    have h : 0 < (2:ℕ)^(2^n) := by positivity
    omega
  have hΛ : 0<Λ := lt_of_lt_of_le zero_lt_one (listCap_ge_one _ _ _ _ _ _ hMnat ht')
  have hM : 0<M := by dsimp [M]; positivity
  have hMpow : M=(2:ℝ)^((2:ℝ)^n) := by
    dsimp [M]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have hΛM : Λ≤M := min_le_left _ _
  have hΛA : Λ≤(2:ℝ)^A := by
    have hh : Λ≤(2:ℝ)^a := by
      unfold Λ listCap
      push_cast
      exact min_le_right _ _
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha)
  change (2:ℝ)^(max 0 (tensorGap n b r α)) ≤ M/Λ
  by_cases hg : tensorGap n b r α ≤ 0
  · rw [max_eq_left hg, Real.rpow_zero]
    exact (le_div_iff₀ hΛ).mpr (by simpa using hΛM)
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hg))]
    change (2:ℝ)^((2:ℝ)^n-A)≤M/Λ
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),← hMpow]
    exact div_le_div_of_nonneg_left hM.le hΛ hΛA

/-- Corollary 13: the explicit bit-information and mixture-count separation
on the recovered full binary tensor code, using the actual distortion event. -/
theorem tensor_code_separation {K A : Type} [Fintype K] [DecidableEq K]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (n b r t : ℕ) (hb : 1≤b) (hr : 1≤r)
    (α : ℝ) (hα : 0≤α) (hα' : α<1/2) (ht : (t:ℝ)≤α*(2:ℝ)^n)
    (E : (K → A) → Row n → Bool) (T : K → Recovery (Row n) A)
    (L : Row n → Finset K)
    (hlocal : ∀ i z z', (∀ j ∈ L i,z j=z' j) → E z i=E z' i)
    (hL : ∀ i,(L i).card≤b) (hdepth : ∀ j,(T j).depth≤r)
    (ν : (K → A) → ℝ) (hν : ∀ z,0≤ν z) (hν1 : ∑ z,ν z=1)
    (k : (K → A) → (Row n → Bool) → ℝ)
    (hk : ∀ z x,0≤k z x) (hk1 : ∀ z,∑ x,k z x=1)
    (hks : ∀ z x,x∉code n → k z x=0)
    (hunif : ∀ x,∑ z,ν z*k z x=if x∈code n then 1/((code n).card:ℝ) else 0)
    (eta : ℝ) (heta : 0≤eta) (heta' : eta<1/2)
    (hs : 1-eta≤∑ z,ν z*(∑ x ∈ goodWords (code n) E (fun x j => (T j).eval x) t z,k z x)) :
    max 0 ((1-2*eta)*tensorGap n b r α-1)≤wynerGen ν/Real.log 2 ∧
    (∀ (m : ℕ) (w : Fin m → ℝ) (p : Fin m → K → A → ℝ),
      (∀ j,0≤w j) → (∑ j,w j=1) → (∀ j i a,0≤p j i a) →
      (∀ j i,∑ a,p j i a=1) → (∀ z,ν z=∑ j,w j*prodMass (p j) z) →
      (1-2*eta)*(2:ℝ)^(max 0 (tensorGap n b r α)) ≤ (m:ℝ)) := by
  classical
  have hM : 2≤(code n).card := by
    rw [code_card]
    calc
      2=2^1 := by decide
      _≤_ := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^n))
  have hd' : 0<(2:ℝ)^n-2*t := by nlinarith [show 0<(2:ℝ)^n by positivity]
  have ht' : 2*t<2^n := by
    have hh : (2:ℝ)*t < 2^n := by linarith
    exact_mod_cast hh
  have h := robust_representation_obstruction (code n) hM (2^n) t b r ht' hb hr
    E T L hlocal hL hdepth (fun x hx y hy hne => code_distance n x y hx hy hne)
    ν hν hν1 k hk hk1 hks hunif eta heta heta' hs
  dsimp at h
  rw [row_card,code_card] at h
  have hratio := tensor_list_ratio n b r t α hα hα' ht
  dsimp at hratio
  let Λ := listCap (2^(2^n)) (3^n) (2^n) t b r
  let M : ℝ := ((2^(2^n):ℕ):ℝ)
  have hLpos : 0<Λ := lt_of_lt_of_le zero_lt_one
    (listCap_ge_one _ _ _ _ _ _ (Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^(2^n))) ht')
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) hratio
  rw [Real.log_rpow (by norm_num : (0:ℝ)<2)] at hlog
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hgap : tensorGap n b r α≤Real.log (M/Λ)/Real.log 2 := by
    apply (le_max_right 0 _).trans
    apply (le_div_iff₀ hlog2).mpr
    exact hlog
  have hη : 0≤1-2*eta := by linarith
  refine ⟨(max_le_max le_rfl (sub_le_sub_right (mul_le_mul_of_nonneg_left hgap hη) _)).trans h.1,?_⟩
  intro m w p hw hw1 hp hp1 hmix
  have hm : (1-2*eta)*(M/Λ) ≤ (m:ℝ) := by
    rw [← mul_div_assoc]
    exact h.2 m w p hw hw1 hp hp1 hmix
  exact (mul_le_mul_of_nonneg_left hratio hη).trans hm

/-- Exponential versus polynomial asymptotic mechanism: any nonnegative
sequence whose polynomial budget times (3/4)^n tends to zero eventually
has a tensor-gap lower bound of half of 2^n. -/
theorem tensor_gap_eventually {B : ℕ → ℝ} (α : ℝ) (hα : α<1/2)
    (hdecay : Filter.Tendsto (fun n => B n*(3/4:ℝ)^n) Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop,
      (2:ℝ)^n/2≤(2:ℝ)^n-B n*(3/2:ℝ)^n/(1-2*α) := by
  have hden : 0<1-2*α := by linarith
  have ht : ∀ᶠ n in Filter.atTop, B n*(3/4:ℝ)^n<(1-2*α)/2 :=
    (tendsto_order.mp hdecay).2 _ (by positivity)
  filter_upwards [ht] with n hn
  have hpow : 0<(2:ℝ)^n := by positivity
  have he : (3/2:ℝ)^n=(3/4:ℝ)^n*(2:ℝ)^n := by
    rw [← mul_pow]
    norm_num
  rw [he]
  have h := mul_le_mul_of_nonneg_right hn.le hpow.le
  have h' : B n*((3/4:ℝ)^n*(2:ℝ)^n)/(1-2*α)≤(2:ℝ)^n/2 := by
    apply (div_le_iff₀ hden).mpr
    linarith only [h, show B n * ((3/4:ℝ)^n*(2:ℝ)^n)=B n*(3/4:ℝ)^n*(2:ℝ)^n by ring,
      show (2:ℝ)^n/2*(1-2*α)=(1-2*α)/2*(2:ℝ)^n by ring]
  linarith

/-- The manuscript's polynomial-budget specialization of the asymptotic gap.
The decay hypothesis is discharged by the pinned Mathlib geometric limit. -/
theorem tensor_gap_polynomial {B : ℕ → ℝ} (α : ℝ) (hα : α<1/2)
    (C : ℝ) (k : ℕ) (hC : 0≤C)
    (hB : ∀ n,0≤B n ∧ B n≤C*(n:ℝ)^k) :
    ∀ᶠ n in Filter.atTop,
      (2:ℝ)^n/2≤(2:ℝ)^n-B n*(3/2:ℝ)^n/(1-2*α) := by
  apply tensor_gap_eventually α hα
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (show (0:ℝ)≤3/4 by norm_num) (show (3/4:ℝ)<1 by norm_num)).const_mul C
  have hlim' : Filter.Tendsto (fun n : ℕ => C*((n:ℝ)^k*(3/4:ℝ)^n))
      Filter.atTop (nhds 0) := by simpa only [mul_zero] using hlim
  apply squeeze_zero (fun n => mul_nonneg (hB n).1 (by positivity)) ?_ hlim'
  intro n
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hB n).2 (by positivity)

end
end Nightfall.TC21
#print axioms Nightfall.TC21.tensor_gap_polynomial
#print axioms Nightfall.TC21.tensor_code_separation
#print axioms Nightfall.TC21.tensor_gap_eventually
