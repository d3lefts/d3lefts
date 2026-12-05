import GEParallelOptimum

namespace Nightfall.GEv6.Mix
open Finset Classical Nightfall.GEv6.LocalMove Nightfall.GEv6.ParallelOptimum
noncomputable section
variable {n : ℕ} {W : Type*} [Fintype W]

def affineRow (D : Submodule (ZMod 2) (Word n)) (a : Word n) :=
  unif (cosetSet D a)

theorem affineRow_entropy (D : Submodule (ZMod 2) (Word n)) (a : Word n) :
    entropy (affineRow D a) = (Module.finrank (ZMod 2) D : ℝ) * Real.log 2 := by
  rw [affineRow,unif_entropy _ (cosetSet_nonempty _ _),cosetSet_card]
  push_cast
  rw [Real.log_pow]

theorem common_subcode_invariant (C : Submodule (ZMod 2) (Word n))
    (D : W → Submodule (ZMod 2) (Word n)) (a : W → Word n) (w : W → ℝ)
    (hCD : ∀ i, C ≤ D i) (x : Word n) (c : C) :
    mixture w (fun i => affineRow (D i) (a i)) (x+c.val) =
    mixture w (fun i => affineRow (D i) (a i)) x := by
  unfold mixture
  apply sum_congr rfl
  intro i _
  have hc := hCD i c.property
  have he : x + c.val ∈ cosetSet (D i) (a i) ↔ x ∈ cosetSet (D i) (a i) := by
    simp only [cosetSet, mem_filter, mem_univ, true_and]
    rw [show x + c.val - a i = (x - a i) + c.val by abel]
    constructor
    · intro h
      simpa using (D i).sub_mem h hc
    · exact fun h => (D i).add_mem h hc
  simp [affineRow, unif, he]

theorem invariant_coset_mixture (C : Submodule (ZMod 2) (Word n)) (p : Word n → ℝ)
    (hi : ∀ x (c : C), p (x + c.val) = p x) : mixture p (affineRow C) = p := by
  funext z
  have hs (x : Word n) : z ∈ cosetSet C x ↔ x ∈ cosetSet C z := by
    simp only [cosetSet,mem_filter,mem_univ,true_and]
    rw [show z-x = -(x-z) by abel, C.neg_mem_iff]
  have he (x : Word n) (hx : x ∈ cosetSet C z) : p x = p z := by
    have h := hi z ⟨x-z,(mem_filter.mp hx).2⟩
    change p (z + (x-z)) = p z at h
    rwa [show z+(x-z)=x by abel] at h
  let N : ℝ := (cosetSet C z).card
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast (card_pos.mpr (cosetSet_nonempty C z)).ne'
  have ht (x : Word n) : p x * affineRow C x z =
      (if x ∈ cosetSet C z then p z / N else 0) := by
    have hc : (cosetSet C x).card = (cosetSet C z).card :=
      (cosetSet_card C x).trans (cosetSet_card C z).symm
    by_cases hx : x ∈ cosetSet C z
    · simp [affineRow,unif,hs,hx,hc,N,he x hx,div_eq_mul_inv]
    · simp [affineRow,unif,hs,hx]
  unfold mixture
  simp_rw [ht]
  rw [← Finset.sum_filter]
  have hf : univ.filter (fun x => x ∈ cosetSet C z) = cosetSet C z := by ext x; simp
  rw [hf,Finset.sum_const,nsmul_eq_mul]
  change N * (p z / N) = p z
  field_simp

/-- Refining the actual mixture to uniform common-code cosets increases the
mutual information by the exact average dimension difference, in nats. -/
theorem common_subcode_information (C : Submodule (ZMod 2) (Word n))
    (D : W → Submodule (ZMod 2) (Word n)) (a : W → Word n) (w : W → ℝ)
    (hw : ∑ i, w i = 1) (hCD : ∀ i, C ≤ D i) :
    let Q := fun i => affineRow (D i) (a i)
    let p := mixture w Q
    generatorInfo p (affineRow C) = generatorInfo w Q +
      ∑ i, w i * ((Module.finrank (ZMod 2) (D i) : ℝ) - Module.finrank (ZMod 2) C) * Real.log 2 := by
  dsimp only
  let Q := fun i => affineRow (D i) (a i)
  let p := mixture w Q
  change generatorInfo p (affineRow C) = generatorInfo w Q + _
  have hm := invariant_coset_mixture C p (common_subcode_invariant C D a w hCD)
  have hp : ∑ x, p x = 1 := by
    unfold p mixture
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simpa [Q,affineRow,unif_total _ (cosetSet_nonempty _ _)] using hw
  unfold generatorInfo
  rw [hm]
  change entropy p - _ = entropy p - _ + _
  simp_rw [Q,affineRow_entropy]
  rw [← Finset.sum_mul, hp, one_mul]
  simp_rw [mul_sub,sub_mul,Finset.sum_sub_distrib]
  simp_rw [mul_assoc]
  have hconst : (∑ i, w i * ((Module.finrank (ZMod 2) C : ℝ) * Real.log 2)) = (Module.finrank (ZMod 2) C : ℝ) * Real.log 2 := by
    rw [← Finset.sum_mul, hw, one_mul]
  rw [hconst]
  ring

end
end Nightfall.GEv6.Mix
