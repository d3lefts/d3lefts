import GECommonSubcode

namespace Nightfall.GEv6.Mix
open Finset Classical Nightfall.GEv6.LocalMove Nightfall.GEv6.ParallelOptimum
noncomputable section
variable {n : ℕ}

theorem same_coset_iff (C : Submodule (ZMod 2) (Word n)) (x z : Word n) :
    cosetSet C x = cosetSet C z ↔ x ∈ cosetSet C z := by
  constructor
  · intro h
    rw [← h]
    simp [cosetSet]
  · intro hx
    have h : x-z ∈ C := (mem_filter.mp hx).2
    ext y
    simp only [cosetSet, mem_filter, mem_univ, true_and]
    constructor
    · intro hy
      rw [show y-z = (y-x)+(x-z) by abel]
      exact C.add_mem hy h
    · intro hy
      have e : y-x = (y-z) - (x-z) := by abel
      rw [e]
      exact C.sub_mem hy h

/-- For invariant p, each positive coset contributes exactly dim(C)
bits of conditional entropy; empty cosets have zero weight. -/
theorem invariant_coset_entropy (C : Submodule (ZMod 2) (Word n)) (p : Word n → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hi : ∀ x (c : C), p (x + c.val) = p x) :
    entropy p = entropy (sliceMass (cosetSet C) p) +
      (Module.finrank (ZMod 2) C : ℝ) * Real.log 2 := by
  let g := cosetSet C
  let mass := sliceMass g p
  have htot : ∑ K, mass K = 1 := by
    unfold mass sliceMass
    rw [sum_comm]
    simpa using hp1
  have ht (K : Finset (Word n)) : mass K * entropy (conditionalMass g p K) =
      mass K * ((Module.finrank (ZMod 2) C : ℝ) * Real.log 2) := by
    by_cases hk : mass K = 0
    · simp [hk]
    have hex : ∃ z, g z = K := by
      by_contra! h
      exact hk (by simp [mass,sliceMass,h])
    obtain ⟨z,rfl⟩ := hex
    have hc : ∀ x ∈ g z, p x = p z := by
      intro x hx
      have h := hi z ⟨x-z,(mem_filter.mp hx).2⟩
      change p (z+(x-z)) = p z at h
      rwa [show z+(x-z)=x by abel] at h
    have hm : mass (g z) = ((g z).card : ℝ) * p z := by
      unfold mass sliceMass
      change (∑ x, if cosetSet C x = cosetSet C z then p x else 0) = _
      simp_rw [same_coset_iff]
      rw [← sum_filter]
      have hf : univ.filter (fun x => x ∈ cosetSet C z) = g z := by ext x; simp [g]
      rw [hf, sum_congr rfl hc, sum_const, nsmul_eq_mul]
    have hpz : p z ≠ 0 := fun h => hk (by rw [hm,h,mul_zero])
    have hcard : ((g z).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (cosetSet_nonempty C z)).ne'
    have hrow : conditionalMass g p (g z) = affineRow C z := by
      funext x
      unfold conditionalMass affineRow unif
      rw [show sliceMass g p (g z) = mass (g z) from rfl]
      simp only [g, same_coset_iff]
      by_cases hx : x ∈ cosetSet C z
      · rw [if_pos hx,if_pos hx,hc x hx,hm]
        change p z / (((g z).card : ℝ) * p z) = 1 / ((g z).card : ℝ)
        field_simp
      · simp [hx]
    rw [hrow,affineRow_entropy]
  rw [entropy_coarsening g p hp]
  change _ + (∑ K, mass K * entropy (conditionalMass g p K)) = _
  simp_rw [ht]
  rw [← sum_mul,htot,one_mul]

theorem common_subcode_coset_entropy {W : Type*} [Fintype W]
    (C : Submodule (ZMod 2) (Word n)) (D : W → Submodule (ZMod 2) (Word n))
    (a : W → Word n) (w : W → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hCD : ∀ i, C ≤ D i) :
    let Q := fun i => affineRow (D i) (a i)
    let p := mixture w Q
    entropy (sliceMass (cosetSet C) p) = generatorInfo w Q +
      ∑ i, w i * ((Module.finrank (ZMod 2) (D i) : ℝ) - Module.finrank (ZMod 2) C) * Real.log 2 := by
  let Q := fun i => affineRow (D i) (a i)
  let p := mixture w Q
  have hi := common_subcode_invariant C D a w hCD
  have hp (x : Word n) : 0 ≤ p x := sum_nonneg fun i _ =>
    mul_nonneg (hw0 i) (unif_nonneg _ _)
  have hp1 : ∑ x, p x = 1 := by
    unfold p mixture
    rw [sum_comm]
    simp_rw [← mul_sum]
    simpa [Q,affineRow,unif_total _ (cosetSet_nonempty _ _)] using hw
  have hf := invariant_coset_entropy C p hp hp1 hi
  have hgi : generatorInfo p (affineRow C) = entropy (sliceMass (cosetSet C) p) := by
    unfold generatorInfo
    rw [invariant_coset_mixture C p hi]
    simp_rw [affineRow_entropy]
    rw [← sum_mul,hp1,one_mul,hf]
    ring
  change entropy (sliceMass (cosetSet C) p) = _
  rw [← hgi]
  exact common_subcode_information C D a w hw hCD

end
end Nightfall.GEv6.Mix
