import TensorRisk

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval)
open Nightfall.TensorCharacterV12.Wave4 (prefixTensor Coord)
open Nightfall.TensorCharacterV21 (F2 secretSigns HasDegree risk tv clip polynomial_loss_transfer)
open Nightfall.TensorCharacterV12.FiberCount (primitiveFiber Kbound)
set_option maxHeartbeats 20000000
noncomputable section

/-- The actual pushforward of the uniform secret law, not an arbitrary
distribution assumed to have the required risk. -/
def tensorLaw {I P : Type*} [Fintype P] [DecidableEq P] (g : I → P → F2) (x : I → Bool) : ℝ := by
  classical
  exact ∑ s : P → F2, if secretSigns g s = x then
    1 / (Fintype.card (P → F2) : ℝ) else 0

theorem tensorLaw_nonneg {I P : Type*} [Fintype P] [DecidableEq P] (g : I → P → F2) (x : I → Bool) :
    0 ≤ tensorLaw g x := by
  classical
  unfold tensorLaw
  apply Finset.sum_nonneg
  intro s _
  split_ifs <;> positivity

theorem tensorLaw_expect {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
    (g : I → P → F2) (h : (I → Bool) → ℝ) :
    (∑ x, tensorLaw g x * h x) =
      (∑ s : P → F2, h (secretSigns g s)) / (Fintype.card (P → F2) : ℝ) := by
  classical
  unfold tensorLaw
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single (secretSigns g s)]
  · simp <;> ring
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

theorem tensorLaw_total {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] (g : I → P → F2) :
    ∑ x, tensorLaw g x = 1 := by
  classical
  have h := tensorLaw_expect g (fun _ => (1:ℝ))
  have hN : (Fintype.card (P → F2) : ℝ) ≠ 0 := by positivity
  simpa [hN] using h

/-- Corollary 11 in the actual tensor source, with its exact query budget.
The fiber bound is supplied by Lemma 9; the original-coordinate estimator
and all ambient degree, norm and reference-risk properties are constructed. -/
theorem tensor_loss_transfer_of_fiber {I K : Type*} [Fintype I] [LinearOrder I]
    [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j, f i j ≠ 0) (hinj : Function.Injective (prefixTensor f L))
    (hK : 1 ≤ Fintype.card K) (d : ℕ) (hd : 1 ≤ d) (Kf : ℕ) (hKf : 1 ≤ Kf)
    (hfib : ∀ z, (primitiveFiber (prefixTensor f L) d z).card ≤ Kf)
    (c : Coeff I) (hc : Degree c d)
    (hbd : ∀ x, 0 ≤ ambientEval x c ∧ ambientEval x c ≤ 1)
    (nu : (I → Bool) → ℝ) (hnu : ∀ x, 0 ≤ nu x) (hnmass : ∑ x, nu x = 1)
    (r D D0 : ℝ) (hr : 0 < r)
    (hdisc : ∀ h : (I → Bool) → ℝ, HasDegree h (2*d) →
      (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
      |(∑ x, nu x*h x)-(∑ x, tensorLaw (prefixTensor f L) x*h x)| ≤ D) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(Kf:ℝ)*(2*(d:ℝ)^2*3^(d-1)*Wt d (Qn K) L)^2/r⌋₊ ∧
      ∃ F : (I → Bool) → ℝ,
        (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
        (∀ x y, (∀ i ∈ J, x i = y i) → F x = F y) ∧
        risk nu (fun x => ambientEval x c) F ≤ r+(1+Wt d (Qn K) L)^2*D ∧
        risk nu (fun x => ambientEval x c) F ≤ r+tv (tensorLaw (prefixTensor f L)) nu ∧
        (0 ≤ D0 → (∀ x, nu x ≤ D0*tensorLaw (prefixTensor f L) x) →
          risk nu (fun x => ambientEval x c) F ≤ D0*r) := by
  classical
  have hB : Bounded c 1 := fun x => by
    rw [abs_of_nonneg (hbd x).1]
    exact (hbd x).2
  obtain ⟨J,hJ,a,ha,hAb,hdep,hR⟩ :=
    tensor_risk_of_fiber f L hb hinj hK d hd Kf hKf hfib c hc hB r hr
  let mu := tensorLaw (prefixTensor f L)
  have hR' : risk mu (fun x => ambientEval x c) (fun x => ambientEval x a) ≤ r := by
    unfold risk
    change (∑ x, tensorLaw (prefixTensor f L) x *
      (ambientEval x c - ambientEval x a)^2) ≤ r
    rw [tensorLaw_expect (prefixTensor f L) (fun x => (ambientEval x c - ambientEval x a)^2)]
    have hN : 0 < (Fintype.card (Coord K L → F2) : ℝ) := by positivity
    exact (div_le_iff₀ hN).mpr (by simpa [mul_comm] using hR)
  have hW : 0 ≤ Wt d (Qn K) L :=
    (show (0:ℝ) ≤ 1 by norm_num).trans (Wabs_ge_one _ _ (Aop_nonneg d (Qn K) L))
  have h := polynomial_loss_transfer mu nu (fun x => ambientEval x c)
    (fun x => ambientEval x a) d (Wt d (Qn K) L) r D D0
    (tensorLaw_nonneg _) hnu (tensorLaw_total _) hnmass hbd hW hAb
    (ambient_hasDegree c d hc) (ambient_hasDegree a d ha) hR' hdisc
  refine ⟨J,hJ,fun x => clip (ambientEval x a),fun x =>
    Nightfall.TensorCharacterV21.clip_range _,?_,h⟩
  intro x y hxy
  exact congrArg clip (hdep x y hxy)

/-- The norm penalty has the manuscript's polynomial exponent. -/
theorem transfer_penalty_poly (Q d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      (1+Wt d Q L)^2 ≤ C*(L:ℝ)^(2*(d-2)) := by
  obtain ⟨C,hC,h⟩ := Wt_poly_all Q d
  refine ⟨(1+C)^2,by positivity,?_⟩
  intro L hL
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 1 ≤ (L:ℝ)^(d-2) := one_le_pow₀ hL'
  have hW : 0 ≤ Wt d Q L :=
    (show (0:ℝ) ≤ 1 by norm_num).trans (Wabs_ge_one _ _ (Aop_nonneg d Q L))
  have hsum : 1+Wt d Q L ≤ (1+C)*(L:ℝ)^(d-2) := by
    have := add_le_add hp (h L hL)
    linarith only [this,show (1+C)*(L:ℝ)^(d-2) = (L:ℝ)^(d-2)+C*(L:ℝ)^(d-2) by ring]
  calc
    _ ≤ ((1+C)*(L:ℝ)^(d-2))^2 :=
      pow_le_pow_left₀ (by positivity) hsum 2
    _ = _ := by rw [mul_pow,← pow_mul]; congr 2 <;> omega

end
end Nightfall.TC21
#print axioms Nightfall.TC21.tensor_loss_transfer_of_fiber
#print axioms Nightfall.TC21.transfer_penalty_poly
