import TC31Terminal
import TC31Fiber
import TC31Lower
import QuantumTerminal

namespace Nightfall.TC31
open Finset
open Nightfall.TC21
open Nightfall.AllOrder Nightfall.AllOrder.Quantum
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval)
open Nightfall.TensorCharacterV12.Wave4 (prefixTensor Coord)
open Nightfall.TensorCharacterV21 (F2 secretSigns clip querySign)
open Nightfall.TensorCharacterV12.FiberCount (primitiveFiber)
noncomputable section
set_option maxHeartbeats 30000000

section FiberMaximum
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

def fiberMaximum (g : I → P → F2) (d : ℕ) : ℕ :=
  univ.sup (fun z : P → F2 => (primitiveFiber g d z).card)

theorem fiber_le_maximum (g : I → P → F2) (d : ℕ) (z : P → F2) :
    (primitiveFiber g d z).card ≤ fiberMaximum g d :=
  Finset.le_sup (f := fun z => (primitiveFiber g d z).card) (Finset.mem_univ z)

theorem fiberMaximum_ge_one (g : I → P → F2) (d : ℕ) :
    1 ≤ fiberMaximum g d := by
  have hm : (∅ : Finset I) ∈ (univ : Finset (Finset I)).filter
      (fun U => Nightfall.TensorCharacterV12.Wave6.Primitive g U ∧ U.card ≤ d ∧
        (∑ i ∈ U, g i) = 0) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, by simp, by simp⟩
    intro C hC hn
    have he : C = ∅ := Finset.subset_empty.mp hC
    exact False.elim (hn.ne_empty he)
  have h : (∅ : Finset I) ∈ primitiveFiber g d 0 := by
    unfold primitiveFiber
    convert hm
  exact Nat.lt_of_lt_of_le (Finset.card_pos.mpr ⟨∅, h⟩) (fiber_le_maximum g d 0)

end FiberMaximum

variable {I P : Type*} [Fintype I] [LinearOrder I] [Fintype P] [DecidableEq P]

theorem markov_finite {X : Type*} [Fintype X] (f : X → ℝ)
    (ε δ : ℝ) (hε : 0<ε)
    (h : ∑ x,f x^2 ≤ (Fintype.card X:ℝ)*(ε^2*δ)) :
    ((univ.filter (fun x => ε < |f x|)).card:ℝ)≤δ*Fintype.card X := by
  classical
  let B := univ.filter (fun x => ε < |f x|)
  have hsum : (B.card:ℝ)*ε^2≤∑ x ∈ B,f x^2 := by
    calc
      _ = ∑ _x ∈ B,ε^2 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        have hh := (Finset.mem_filter.mp hx).2
        rw [← sq_abs (f x)]
        exact pow_le_pow_left₀ hε.le hh.le 2
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
    (fun x _ _ => sq_nonneg (f x))
  have he : (B.card:ℝ)*ε^2≤(δ*Fintype.card X)*ε^2 := by
    calc
      _≤∑ x ∈ B,f x^2 := hsum
      _≤∑ x,f x^2 := hsub
      _≤_ := by linarith only [h,show (Fintype.card X:ℝ)*(ε^2*δ)=(δ*Fintype.card X)*ε^2 by ring]
  exact le_of_mul_le_mul_right he (sq_pos_of_pos hε)

theorem actual_general_simulation (g : I → P → F2) (d : ℕ) (hd : 1≤d)
    (Kf : ℕ) (hKf : 1≤Kf) (hfib : ∀ z,(primitiveFiber g d z).card≤Kf)
    (c : Coeff I) (hc : Degree c d) (hbd : Bounded c 1)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
      ⌊(Kf:ℝ)*(2*(d:ℝ)^2*3^(d-1)*W31 d)^2/(ε^2*δ)⌋₊ ∧
      ∃ F : (J → Bool) → ℝ,
        ((univ.filter (fun s : P → F2 =>
          ε < |F (fun i => secretSigns g s i.val)-ambientEval (secretSigns g s) c|)).card:ℝ)
          ≤δ*Fintype.card (P → F2) := by
  classical
  obtain ⟨J,hJ,a,ha,hAb,hdep,hR⟩ :=
    actual_general_risk g d hd Kf hKf hfib c hc hbd (ε^2*δ) (by positivity)
  let extend (y : J → Bool) : I → Bool :=
    fun i => if hi : i∈J then y ⟨i,hi⟩ else false
  let F (y : J → Bool) := ambientEval (extend y) a
  have he (s : P → F2) : F (fun i => secretSigns g s i.val) =
      ambientEval (secretSigns g s) a := by
    apply hdep
    intro i hi
    simp [extend,hi]
  refine ⟨J,hJ,F,?_⟩
  simp_rw [he]
  apply markov_finite _ ε δ hε
  refine (Finset.sum_congr rfl (fun s _ => ?_)).trans_le hR
  beta_reduce
  ring

theorem actual_simulation_maximum (g : I → P → F2) (d : ℕ) (hd : 1≤d)
    (c : Coeff I) (hc : Degree c d) (hbd : Bounded c 1)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
      ⌊(fiberMaximum g d:ℝ)*(2*(d:ℝ)^2*3^(d-1)*W31 d)^2/(ε^2*δ)⌋₊ ∧
      ∃ F : (J → Bool) → ℝ,
        ((univ.filter (fun s : P → F2 =>
          ε < |F (fun i => secretSigns g s i.val)-ambientEval (secretSigns g s) c|)).card:ℝ)
          ≤δ*Fintype.card (P → F2) :=
  actual_general_simulation g d hd (fiberMaximum g d) (fiberMaximum_ge_one g d)
    (fiber_le_maximum g d) c hc hbd ε δ hε hδ

theorem actual_risk_maximum (g : I → P → F2) (d : ℕ) (hd : 1≤d)
    (c : Coeff I) (hc : Degree c d) (hbd : Bounded c 1)
    (r : ℝ) (hr : 0<r) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
      ⌊(fiberMaximum g d:ℝ)*(2*(d:ℝ)^2*3^(d-1)*W31 d)^2/r⌋₊ ∧
      ∃ a : Coeff I, Degree a d ∧ Bounded a (W31 d) ∧
        (∀ x y : I → Bool,(∀ i∈J,x i=y i) → ambientEval x a=ambientEval y a) ∧
        (∑ s : P → F2,(ambientEval (secretSigns g s) c-
          ambientEval (secretSigns g s) a)^2)≤(Fintype.card (P → F2):ℝ)*r :=
  actual_general_risk g d hd (fiberMaximum g d) (fiberMaximum_ge_one g d)
    (fiber_le_maximum g d) c hc hbd r hr

theorem actual_acceptance_clipped (g : I → P → F2) (d : ℕ) (hd : 1≤d)
    (Kf : ℕ) (hKf : 1≤Kf) (hfib : ∀ z,(primitiveFiber g d z).card≤Kf)
    (c : Coeff I) (hc : Degree c d)
    (hbd : ∀ x,0≤ambientEval x c ∧ ambientEval x c≤1)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
      ⌊(Kf:ℝ)*(2*(d:ℝ)^2*3^(d-1)*W31 d)^2/(ε^2*δ)⌋₊ ∧
      ∃ F : (J → Bool) → ℝ,(∀ y,0≤F y ∧ F y≤1) ∧
        ((univ.filter (fun s : P → F2 =>
          ε < |F (fun i => secretSigns g s i.val)-ambientEval (secretSigns g s) c|)).card:ℝ)
          ≤δ*Fintype.card (P → F2) := by
  classical
  have hb : Bounded c 1 := fun x => by
    rw [abs_of_nonneg (hbd x).1]
    exact (hbd x).2
  obtain ⟨J,hJ,F,hF⟩ := actual_general_simulation g d hd Kf hKf hfib c hc hb ε δ hε hδ
  refine ⟨J,hJ,fun y => clip (F y),fun y => Nightfall.TensorCharacterV21.clip_range _,?_⟩
  apply le_trans _ hF
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro s hs
  obtain ⟨hs0,hs1⟩ := Finset.mem_filter.mp hs
  refine Finset.mem_filter.mpr ⟨hs0,?_⟩
  let a := ambientEval (secretSigns g s) c
  let b := F (fun i => secretSigns g s i.val)
  have hsq := Nightfall.TensorCharacterV21.clip_loss_le a b (hbd _)
  rw [← sq_abs (a-clip b),← sq_abs (a-b),abs_sub_comm a (clip b),abs_sub_comm a b] at hsq
  have hab : |clip b-a|≤|b-a| := by
    by_contra! hn
    have hp : 0 < |clip b-a|+|b-a| := by linarith [abs_nonneg (b-a)]
    nlinarith [mul_pos (sub_pos.mpr hn) hp]
  exact lt_of_lt_of_le hs1 hab

theorem actual_tensor_simulation {K : Type*} [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j,f i j≠0) (hinj : Function.Injective (prefixTensor f L))
    (hK : 1≤Fintype.card K) (d : ℕ) (hd : 1≤d)
    (c : Coeff I) (hc : Degree c d) (hbd : Bounded c 1)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
      ⌊(B31 L (Qn K) d:ℝ)*(2*(d:ℝ)^2*3^(d-1)*W31 d)^2/(ε^2*δ)⌋₊ ∧
      ∃ F : (J → Bool) → ℝ,
        ((univ.filter (fun s : Coord K L → F2 =>
          ε < |F (fun i => secretSigns (prefixTensor f L) s i.val)-
            ambientEval (secretSigns (prefixTensor f L) s) c|)).card:ℝ)
          ≤δ*Fintype.card (Coord K L → F2) :=
  actual_general_simulation (prefixTensor f L) d hd (B31 L (Qn K) d)
    (B31_pos _ _ _) (fun z => primitive_fiber_sharp f L hb hinj hK d hd z)
    c hc hbd ε δ hε hδ

theorem query_numerator_poly (Q d : ℕ) (hd : 1≤d) :
    ∃ C : ℝ,0≤C ∧ ∀ L : ℕ,1≤L →
      (B31 L Q d:ℝ)*(2*(d:ℝ)^2*3^(d-1)*W31 d)^2≤C*(L:ℝ)^(d-1) := by
  obtain ⟨C,hC,h⟩ := B31_poly Q d hd
  let G : ℝ := 2*(d:ℝ)^2*3^(d-1)*W31 d
  refine ⟨C*G^2,mul_nonneg hC (sq_nonneg _),?_⟩
  intro L hL
  change (B31 L Q d:ℝ)*G^2≤C*G^2*(L:ℝ)^(d-1)
  calc
    _≤(C*(L:ℝ)^(d-1))*G^2 := mul_le_mul_of_nonneg_right (h L hL) (sq_nonneg _)
    _=_ := by ring

end
end Nightfall.TC31
#print axioms Nightfall.TC31.actual_risk_maximum
#print axioms Nightfall.TC31.actual_simulation_maximum
#print axioms Nightfall.TC31.actual_tensor_simulation
#print axioms Nightfall.TC31.query_numerator_poly
