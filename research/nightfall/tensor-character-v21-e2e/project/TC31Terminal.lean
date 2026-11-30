import TC31Risk
import TC31Average
import TensorShift

namespace Nightfall.TC31
open Finset
open Nightfall.TC21
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval)
open Nightfall.TensorCharacterV21 (F2 secretSigns HasDegree risk tv clip polynomial_loss_transfer)
open Nightfall.TensorCharacterV12.FiberCount (primitiveFiber)
noncomputable section
set_option maxHeartbeats 20000000

def W31 (d : ℕ) : ℝ := normProduct (2 * chebAtTwo d) d

theorem W31_ge_one (d : ℕ) : 1 ≤ W31 d :=
  normProduct_ge_one _ (by linarith [chebAtTwo_nonneg d]) _

variable {I P : Type*} [Fintype I] [LinearOrder I] [Fintype P] [DecidableEq P]

theorem actual_general_risk
    (g : I → P → F2) (d : ℕ) (hd : 1 ≤ d) (Kf : ℕ) (hKf : 1 ≤ Kf)
    (hfib : ∀ z, (primitiveFiber g d z).card ≤ Kf)
    (c : Coeff I) (hc : Degree c d) (hbd : Bounded c 1)
    (r : ℝ) (hr : 0 < r) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(Kf:ℝ) * (2 * (d:ℝ)^2 * 3^(d-1) * W31 d)^2 / r⌋₊ ∧
      ∃ a : Coeff I, Degree a d ∧ Bounded a (W31 d) ∧
        (∀ x y : I → Bool, (∀ i ∈ J, x i = y i) → ambientEval x a = ambientEval y a) ∧
        (∑ s : P → F2,
          (ambientEval (secretSigns (g) s) c -
           ambientEval (secretSigns (g) s) a)^2) ≤
          (Fintype.card (P → F2) : ℝ)*r := by
  apply general_risk_of_projection g d hd Kf hKf hfib (W31 d)
    (W31_ge_one d) (filterProjection g d)
  · intro p hp
    exact projection_degree g d d p hp
  · intro p hp
    exact actual_projection_primitive g d p hp
  · intro p chi
    exact projection_code g d p chi
  · intro p hp hb
    simpa [W31] using concrete_projection_norm g d d p 1 (by norm_num) hp hb
  · exact hc
  · exact hbd
  · exact hr

theorem actual_general_shift
    (g : I → P → F2) (d : ℕ) (hd : 1 ≤ d) (Kf : ℕ) (hKf : 1 ≤ Kf)
    (hfib : ∀ z, (primitiveFiber g d z).card ≤ Kf)
    (c : Coeff I) (hc : Degree c d)
    (hbd : ∀ x, 0 ≤ ambientEval x c ∧ ambientEval x c ≤ 1)
    (nu : (I → Bool) → ℝ) (hnu : ∀ x, 0 ≤ nu x) (hnmass : ∑ x, nu x = 1)
    (r D D0 : ℝ) (hr : 0 < r)
    (hdisc : ∀ h : (I → Bool) → ℝ, HasDegree h (2*d) →
      (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
      |(∑ x, nu x*h x)-(∑ x, tensorLaw g x*h x)| ≤ D) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(Kf:ℝ)*(2*(d:ℝ)^2*3^(d-1)*W31 d)^2/r⌋₊ ∧
      ∃ F : (I → Bool) → ℝ,
        (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
        (∀ x y, (∀ i ∈ J, x i = y i) → F x = F y) ∧
        risk nu (fun x => ambientEval x c) F ≤ r+(1+W31 d)^2*D ∧
        risk nu (fun x => ambientEval x c) F ≤ r+tv (tensorLaw g) nu ∧
        (0 ≤ D0 → (∀ x, nu x ≤ D0*tensorLaw g x) →
          risk nu (fun x => ambientEval x c) F ≤ D0*r) := by
  classical
  have hB : Bounded c 1 := fun x => by
    rw [abs_of_nonneg (hbd x).1]
    exact (hbd x).2
  obtain ⟨J,hJ,a,ha,hAb,hdep,hR⟩ :=
    actual_general_risk g d hd Kf hKf hfib c hc hB r hr
  let mu := tensorLaw g
  have hR' : risk mu (fun x => ambientEval x c) (fun x => ambientEval x a) ≤ r := by
    unfold risk
    change (∑ x, tensorLaw g x *
      (ambientEval x c - ambientEval x a)^2) ≤ r
    rw [tensorLaw_expect]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hR)
  have hW : 0 ≤ W31 d :=
    (show (0:ℝ) ≤ 1 by norm_num).trans (W31_ge_one d)
  have h := polynomial_loss_transfer mu nu (fun x => ambientEval x c)
    (fun x => ambientEval x a) d (W31 d) r D D0
    (tensorLaw_nonneg _) hnu (tensorLaw_total _) hnmass hbd hW hAb
    (ambient_hasDegree c d hc) (ambient_hasDegree a d ha) hR' hdisc
  refine ⟨J,hJ,fun x => clip (ambientEval x a),fun x =>
    Nightfall.TensorCharacterV21.clip_range _,?_,h⟩
  intro x y hxy
  exact congrArg clip (hdep x y hxy)


end
end Nightfall.TC31
#print axioms Nightfall.TC31.actual_general_risk
#print axioms Nightfall.TC31.actual_general_shift
