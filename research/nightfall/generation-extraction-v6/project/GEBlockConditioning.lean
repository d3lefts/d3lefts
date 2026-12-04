import GEBlockGenerator

/-! The last conditioning clause of §8.2. A coordinate observation
changes just its own factor (including the scalar normalizer), retaining
the original partition. Positive posterior rows remain admissible,
and the original component label remains a function of the latent. -/
namespace Nightfall.GEv6.BlockProductSupport
open Finset Nightfall.GEv6
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

theorem conditional_same_partition
    (blk : ι → Option ι) (q : Option ι → (∀ i,A i) → ℝ)
    (hq : ∀ b z, 0 ≤ q b z)
    (hloc : ∀ b z z', (∀ i, blk i = b → z i=z' i) → q b z=q b z')
    (p : (∀ i,A i) → ℝ) (he : ∀ z, p z = ∏ b,q b z)
    (i : ι) (a : A i) (hm : 0 < sliceMass (fun z => z i) p a) :
    ∃ q' : Option ι → (∀ i,A i) → ℝ,
      (∀ b z, 0 ≤ q' b z) ∧
      (∀ b z z', (∀ i, blk i=b → z i=z' i) → q' b z=q' b z') ∧
      (∀ z, conditionalMass (fun z => z i) p a z = ∏ b,q' b z) ∧
      (∀ b, b ≠ blk i → q' b=q b) := by
  classical
  let m := sliceMass (fun z => z i) p a
  let q' : Option ι → (∀ i,A i) → ℝ := fun b z =>
    if b=blk i then (if z i=a then q b z/m else 0) else q b z
  refine ⟨q',?_,?_,?_,?_⟩
  · intro b z
    by_cases hb : b=blk i
    · by_cases hz : z i=a
      · simpa [q',hb,hz] using div_nonneg (hq b z) hm.le
      · simp [q',hb,hz]
    · simpa [q',hb] using hq b z
  · intro b z z' h
    have hqeq := hloc b z z' h
    by_cases hb : b=blk i
    · have hi : z i=z' i := h i hb.symm
      have hqe : q (blk i) z = q (blk i) z' := by simpa only [hb] using hqeq
      simp [q',hb,hi,hqe]
    · simp [q',hb,hqeq]
  · intro z
    unfold conditionalMass
    change (if z i=a then p z else 0)/m = ∏ b,q' b z
    by_cases hz : z i=a
    · rw [if_pos hz,he]
      have hprod : (∏ b,q' b z) = q (blk i) z/m *
          ∏ b ∈ (univ.erase (blk i)),q b z := by
        rw [← Finset.mul_prod_erase _ _ (mem_univ (blk i))]
        have hq' : q' (blk i) z=q (blk i) z/m := by simp [q',hz]
        rw [hq']
        congr 1
        apply Finset.prod_congr rfl
        intro b hb
        simp [q', (Finset.mem_erase.mp hb).1]
      rw [hprod,← Finset.mul_prod_erase univ (fun b => q b z) (mem_univ (blk i))]
      ring
    · rw [if_neg hz,zero_div]
      symm
      exact Finset.prod_eq_zero (mem_univ (blk i)) (by simp [q',hz])
  · intro b hb
    funext z
    simp [q',hb]

theorem blockAllowed_condition (k : ℕ) (p : (∀ i,A i) → ℝ)
    (hp : BlockAllowed k p) (i : ι) (a : A i)
    (hm : 0 < sliceMass (fun z => z i) p a) :
    BlockAllowed k (conditionalMass (fun z => z i) p a) := by
  obtain ⟨blk,q,hs,hq,hloc,he,ht⟩ := hp
  obtain ⟨q',hq',hloc',he',_⟩ := conditional_same_partition blk q hq hloc p he i a hm
  exact ⟨blk,q',hs,hq',hloc',he',conditional_total _ p a hm.ne'⟩

/-- No zero-mass posterior row is silently assumed normalized. Positive
posterior weights force the corresponding observation mass to be positive. -/
theorem positive_child_blockAllowed {T : Type} [Fintype T] (k : ℕ)
    (w : T → ℝ) (Q : T → (∀ i,A i) → ℝ)
    (hQ : ∀ t, BlockAllowed k (Q t))
    (i : ι) (a : A i) (t : T)
    (ht : childWeight (fun z => z i) w Q a t ≠ 0) :
    BlockAllowed k (childRow (fun z => z i) Q a t) := by
  have hm : sliceMass (fun z => z i) (Q t) a ≠ 0 := by
    intro hz
    apply ht
    simp [childWeight,hz]
  have hnon := slice_nonneg (fun z => z i) (Q t) (blockAllowed_prob k _ (hQ t)).1 a
  exact blockAllowed_condition k (Q t) (hQ t) i a (lt_of_le_of_ne hnon (Ne.symm hm))

/-- At every positive-probability history, the already fixed component
label remains determined by the latent; conditioning does not replace
it by a new maximal posterior component. -/
theorem posterior_original_label {T K : Type} [Fintype T]
    (w : T → ℝ) (Q : T → (∀ i,A i) → ℝ)
    (cx : (∀ i,A i) → K) (ct : T → K)
    (hs : ∀ t z, w t*Q t z ≠ 0 → cx z=ct t)
    (i : ι) (a : A i) :
    ∀ t z, childWeight (fun z => z i) w Q a t *
      childRow (fun z => z i) Q a t z ≠ 0 → cx z=ct t :=
  child_common_support (fun z => z i) w Q cx ct hs a

end Nightfall.GEv6.BlockProductSupport
