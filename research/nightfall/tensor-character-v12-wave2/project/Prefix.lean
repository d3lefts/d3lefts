import Models

namespace Nightfall.TensorCharacterV12.Wave2
open Finset
set_option maxHeartbeats 5000000
theorem dual_probe {B P : Type*} [Fintype B] [DecidableEq B] [Fintype P]
    (p D : B → P → ZMod 2) (c : B → ZMod 2) (i : B)
    (hd : ∀ j, ∑ x, D i x*p j x = if i = j then 1 else 0) :
    (∑ x, D i x*(∑ j, c j*p j x)) = c i := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, c j*(∑ x, D i x*p j x) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by simp [hd, eq_comm]

theorem prefix_factor_match {B P K : Type*}
    [Fintype B] [DecidableEq B] [Fintype P]
    (p D : B → P → ZMod 2) (b : B → K → ZMod 2)
    (u : P → ZMod 2) (a : K → ZMod 2) (c d : B → ZMod 2)
    (hd : ∀ i j, ∑ x, D i x*p j x = if i = j then 1 else 0)
    (hold : ∀ x, u x = ∑ j, c j*p j x)
    (hnew : ∀ x y, u x*a y = ∑ j, d j*p j x*b j y)
    (ha : a ≠ 0) (hb : ∀ j, b j ≠ 0) :
    ∀ i, c i = d i ∧ (c i ≠ 0 → a = b i) := by
  classical
  intro i
  have hxy : ∀ y, c i*a y = d i*b i y := by
    intro y
    calc
      _ = (∑ x, D i x*(∑ j, c j*p j x))*a y := by rw [dual_probe p D c i (hd i)]
      _ = ∑ x, D i x*(u x*a y) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [hold x]
        ring
      _ = ∑ x, D i x*(∑ j, (d j*b j y)*p j x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hnew x y]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := dual_probe p D (fun j => d j*b j y) i (hd i)
  have htwo : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
    intro z
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases htwo (c i) with hc | hc <;> rcases htwo (d i) with hdi | hdi
  · exact ⟨hc.trans hdi.symm, fun hn => False.elim (hn hc)⟩
  · exfalso
    apply hb i
    funext y
    simpa [hc,hdi] using (hxy y).symm
  · exfalso
    apply ha
    funext y
    simpa [hc,hdi] using hxy y
  · refine ⟨hc.trans hdi.symm, fun _ => ?_⟩
    funext y
    simpa [hc,hdi] using hxy y

theorem prefix_group_projection {B P K : Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (p : B → P → ZMod 2) (b : B → K → ZMod 2)
    (u : P → ZMod 2) (a v : K → ZMod 2) (c : B → ZMod 2)
    (hold : ∀ x, u x = ∑ j, c j*p j x)
    (hmatch : ∀ j, c j ≠ 0 → a = b j) :
    ∀ x, (∑ j, if b j = v then c j*p j x else 0) =
      if a = v then u x else 0 := by
  classical
  intro x
  by_cases hv : a = v
  · rw [if_pos hv, hold x]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hc : c j = 0
    · simp [hc]
    · simp [(hmatch j hc).symm.trans hv]
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hc : c j = 0
    · simp [hc]
    · have hn : b j ≠ v := fun h => hv ((hmatch j hc).trans h)
      simp [hn]

end Nightfall.TensorCharacterV12.Wave2
