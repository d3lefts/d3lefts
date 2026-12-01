import TC31Simulation

/-! Exact manuscript-law correspondence for TC31. This is an independent
source contribution, not a successful kernel receipt. -/
namespace Nightfall.TC31
open Finset
open Nightfall.TC21 (tensorLaw tensorLaw_expect tensorLaw_total)
open Nightfall.TensorCharacterV21 (F2 secretSigns pair pair_add_left binary_cases risk)
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval)
noncomputable section
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

theorem secretSigns_eq_iff_pairs (g : I → P → F2) (s t : P → F2) :
    secretSigns g s = secretSigns g t ↔ ∀ i, pair s (g i) = pair t (g i) := by
  constructor
  · intro h i
    have hi := congrFun h i
    change decide (pair s (g i) = 0) = decide (pair t (g i) = 0) at hi
    rcases binary_cases (pair s (g i)) with hs | hs <;>
      rcases binary_cases (pair t (g i)) with ht | ht <;> simp [hs,ht] at hi ⊢
  · intro h
    funext i
    simp only [secretSigns,h i]

/-- Translation of the secret is a bijection of any two nonempty fibers. -/
theorem tensorLaw_constant_on_image (g : I → P → F2) (s t : P → F2) :
    tensorLaw g (secretSigns g s) = tensorLaw g (secretSigns g t) := by
  classical
  let e : P → F2 := t-s
  have he : s+e=t := by dsimp [e]; abel
  let shift : (P → F2) ≃ (P → F2) :=
    { toFun := fun u => u+e
      invFun := fun u => u-e
      left_inv := fun u => add_sub_cancel_right u e
      right_inv := fun u => sub_add_cancel u e }
  have hshift (u : P → F2) :
      secretSigns g (u+e)=secretSigns g t ↔ secretSigns g u=secretSigns g s := by
    rw [← he,secretSigns_eq_iff_pairs,secretSigns_eq_iff_pairs]
    simp only [pair_add_left]
    constructor
    · intro h i
      exact add_right_cancel (h i)
    · intro h i
      rw [h i]
  unfold tensorLaw
  apply Fintype.sum_equiv shift
  intro u
  change (if secretSigns g u=secretSigns g s then
    1/(Fintype.card (P → F2):ℝ) else 0) =
    (if secretSigns g (u+e)=secretSigns g t then
    1/(Fintype.card (P → F2):ℝ) else 0)
  rw [hshift]

/-- The actual pushforward used by the risk proof is the uniform law on
the image sign group, even when the row family does not span the secret space. -/
theorem tensorLaw_uniform_image (g : I → P → F2) (x : I → Bool) :
    tensorLaw g x = if x ∈ (univ.image (secretSigns g)) then
      1 / ((univ.image (secretSigns g)).card:ℝ) else 0 := by
  classical
  let C : Finset (I → Bool) := univ.image (secretSigns g)
  change tensorLaw g x = if x ∈ C then 1/(C.card:ℝ) else 0
  have hout (y : I → Bool) (hy : y∉C) : tensorLaw g y=0 := by
    unfold tensorLaw
    apply Finset.sum_eq_zero
    intro u _
    apply if_neg
    intro h
    apply hy
    exact Finset.mem_image.mpr ⟨u,mem_univ _,h⟩
  have hin (y : I → Bool) (hy : y∈C) :
      tensorLaw g y=tensorLaw g (secretSigns g 0) := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
    exact tensorLaw_constant_on_image g u 0
  have hC : C.Nonempty := ⟨secretSigns g 0,
    Finset.mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  have hCpos : 0<(C.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hC
  have hsum : (∑ y ∈ C,tensorLaw g y)=1 := by
    rw [← tensorLaw_total g]
    exact Finset.sum_subset (Finset.subset_univ C) (fun y _ hy => hout y hy)
  have hh : (C.card:ℝ)*tensorLaw g (secretSigns g 0)=1 := by
    calc
      _ = ∑ y ∈ C,tensorLaw g (secretSigns g 0) := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ = ∑ y ∈ C,tensorLaw g y :=
        Finset.sum_congr rfl (fun y hy => (hin y hy).symm)
      _ = 1 := hsum
  have hmass : tensorLaw g (secretSigns g 0)=1/(C.card:ℝ) :=
    (eq_div_iff (ne_of_gt hCpos)).mpr (by simpa [mul_comm] using hh)
  by_cases hx : x∈C
  · rw [if_pos hx,hin x hx,hmass]
  · rw [if_neg hx,hout x hx]

/-- Theorem 3's squared risk stated directly on its probability law, not
as an unnormalized secret sum. The query set and bound are unchanged. -/
theorem actual_risk_maximum_law {Jx : Type*} [Fintype Jx] [LinearOrder Jx]
    (g : Jx → P → F2) (d : ℕ) (hd : 1≤d)
    (c : Coeff Jx) (hc : Degree c d) (hbd : Bounded c 1)
    (r : ℝ) (hr : 0<r) :
    ∃ J : Finset Jx, J.card≤min (Fintype.card Jx)
      ⌊(fiberMaximum g d:ℝ)*(2*(d:ℝ)^2*3^(d-1)*W31 d)^2/r⌋₊ ∧
      ∃ a : Coeff Jx, Degree a d ∧ Bounded a (W31 d) ∧
      (∀ x y : Jx → Bool,(∀ i∈J,x i=y i) → ambientEval x a=ambientEval y a) ∧
      risk (tensorLaw g) (fun x => ambientEval x c) (fun x => ambientEval x a)≤r := by
  obtain ⟨J,hJ,a,ha,hAb,hdep,hR⟩ := actual_risk_maximum g d hd c hc hbd r hr
  refine ⟨J,hJ,a,ha,hAb,hdep,?_⟩
  unfold risk
  rw [tensorLaw_expect g (fun x => (ambientEval x c-ambientEval x a)^2)]
  have hN : 0<(Fintype.card (P → F2):ℝ) := by positivity
  exact (div_le_iff₀ hN).mpr (by simpa [mul_comm] using hR)


/-- Exact conversion of secret-event counts to the manuscript's probability
law; also covers non-injective secret-to-sign maps. -/
theorem tensorLaw_event (g : I → P → F2) (E : (I → Bool) → Prop)
    [DecidablePred E] :
    (∑ x, tensorLaw g x * (if E x then (1:ℝ) else 0)) =
      ((univ.filter (fun s : P → F2 => E (secretSigns g s))).card:ℝ) /
        (Fintype.card (P → F2):ℝ) := by
  rw [tensorLaw_expect g (fun x => if E x then (1:ℝ) else 0)]
  congr 1
  rw [← Finset.sum_filter]
  simp

/-- Theorem 3's probability-of-error version, directly on the source law. -/
theorem actual_simulation_maximum_law {Jx : Type*} [Fintype Jx] [LinearOrder Jx]
    (g : Jx → P → F2) (d : ℕ) (hd : 1≤d)
    (c : Coeff Jx) (hc : Degree c d) (hbd : Bounded c 1)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ J : Finset Jx, J.card≤min (Fintype.card Jx)
      ⌊(fiberMaximum g d:ℝ)*(2*(d:ℝ)^2*3^(d-1)*W31 d)^2/(ε^2*δ)⌋₊ ∧
      ∃ F : (J → Bool) → ℝ,
        (∑ x, tensorLaw g x *
          (if ε<|F (fun i => x i.val)-ambientEval x c| then (1:ℝ) else 0))≤δ := by
  classical
  obtain ⟨J,hJ,F,hF⟩ := actual_simulation_maximum g d hd c hc hbd ε δ hε hδ
  refine ⟨J,hJ,F,?_⟩
  rw [tensorLaw_event g (fun x => ε<|F (fun i => x i.val)-ambientEval x c|)]
  have hN : 0<(Fintype.card (P → F2):ℝ) := by positivity
  exact (div_le_iff₀ hN).mpr hF

end
end Nightfall.TC31
#print axioms Nightfall.TC31.secretSigns_eq_iff_pairs
#print axioms Nightfall.TC31.tensorLaw_constant_on_image
#print axioms Nightfall.TC31.tensorLaw_uniform_image
#print axioms Nightfall.TC31.actual_risk_maximum_law
#print axioms Nightfall.TC31.tensorLaw_event
#print axioms Nightfall.TC31.actual_simulation_maximum_law
