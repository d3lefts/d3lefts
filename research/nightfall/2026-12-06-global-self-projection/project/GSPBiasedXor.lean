import GSPRevisedCodingEndpoints
import GSPConditional

namespace Nightfall.GSP.RevisedCoding
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information

noncomputable section

def biasMass (p : ℝ) : Bool → ℝ
  | false => 1 - p
  | true => p

def parity (x : Fin 2 → Bool) : Bool := xor (x 0) (x 1)

def bitPair : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun x := ![x.1,x.2]
  invFun x := (x 0,x 1)
  left_inv x := by cases x; rfl
  right_inv x := by funext i; fin_cases i <;> rfl

theorem xor_mass (p : ℝ) :
    sliceMass parity (prodMass (fun _ : Fin 2 => biasMass p)) =
      biasMass (2 * p * (1-p)) := by
  classical
  funext b
  unfold sliceMass
  rw [← Equiv.sum_comp bitPair]
  cases b <;>
    simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_two, bitPair,
      parity, prodMass, biasMass] <;> ring

theorem xor_fiber_rigid (x y : Fin 2 → Bool) (h : parity x = parity y)
    (hm : ∃ i, ∀ j, j ≠ i → x j = y j) : x = y := by
  obtain ⟨i,hi⟩ := hm
  have hh : x 0 = y 0 ∨ x 1 = y 1 := by
    fin_cases i
    · exact Or.inr (hi 1 (by decide))
    · exact Or.inl (hi 0 (by decide))
  unfold parity at h
  have hr : x 0 = y 0 ∧ x 1 = y 1 := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases g0 : y 0 <;> cases g1 : y 1 <;>
      simp_all
  funext j
  fin_cases j
  · exact hr.1
  · exact hr.2

/-- Literal conditional Wyner information of two independent identically
biased bits, not a substitution of the value of a chosen generator. -/
theorem biased_xor_wyner (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    conditionalWyner parity (prodMass (fun _ : Fin 2 => biasMass p)) / Real.log 2 =
      2 * entropyBits (biasMass p) - entropyBits (biasMass (2 * p * (1-p))) := by
  classical
  have hnonneg (i : Fin 2) (b : Bool) : 0 ≤ biasMass p b := by
    cases b
    · exact sub_nonneg.mpr hp'
    · exact hp
  have hmass (i : Fin 2) : ∑ b, biasMass p b = 1 := by
    simp [Fintype.sum_bool,biasMass]
  have h := independent_label_identity (fun _ : Fin 2 => biasMass p) hnonneg hmass
    (fun _ b => b) parity (fun x y _ _ he hm => xor_fiber_rigid x y he hm)
  have hid : sliceMass (fun b : Bool => b) (biasMass p) = biasMass p := by
    funext b
    simp [sliceMass]
  change conditionalWyner parity (prodMass (fun _ : Fin 2 => biasMass p)) =
      (∑ _ : Fin 2, entropy (sliceMass (fun b : Bool => b) (biasMass p))) -
        entropy (sliceMass parity (prodMass (fun _ : Fin 2 => biasMass p))) at h
  rw [hid,xor_mass] at h
  rw [h]
  simp only [entropyBits, Fin.sum_univ_two]
  ring

end
end Nightfall.GSP.RevisedCoding
