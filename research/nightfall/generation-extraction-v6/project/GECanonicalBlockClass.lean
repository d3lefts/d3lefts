import GEBlockMaximal
import GEBlockConditioning

namespace Nightfall.GEv6.BlockProductSupport
open Finset Nightfall.GEv6.SupportCommon
open Classical
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
abbrev Configuration (A : ι → Type) := ∀ i, A i

def reachClass (ν : Configuration A → ℝ) (k : ℕ) (x : Configuration A) :=
  univ.filter (fun y => Relation.ReflTransGen (Edge {z | 0 < ν z} k) x y)

abbrev ActiveClass (ν : Configuration A → ℝ) (k : ℕ) :=
  {s : Finset (Configuration A) // ∃ x, 0 < ν x ∧ reachClass ν k x = s}

def activeLabel (ν : Configuration A → ℝ) (k : ℕ) (z₀ : {z // 0 < ν z}) (x : Configuration A) :
    ActiveClass ν k :=
  if h : 0 < ν x then ⟨_, x, h, rfl⟩ else ⟨_, z₀.val, z₀.property, rfl⟩

theorem activeLabel_invariant (ν : Configuration A → ℝ) (k : ℕ) (z₀ : {z // 0 < ν z})
    (x y : Configuration A) (h : Relation.ReflTransGen (Edge {z | 0 < ν z} k) x y) :
    activeLabel ν k z₀ x = activeLabel ν k z₀ y := by
  by_cases hx : 0 < ν x
  · have hy : 0 < ν y := reach_mem hx h
    apply Subtype.ext
    simp only [activeLabel, dif_pos hx, dif_pos hy]
    ext z
    simp only [reachClass, mem_filter, mem_univ, true_and]
    exact ⟨fun hz => (reach_symm h).trans hz, fun hz => h.trans hz⟩
  · have hy : ¬ 0 < ν y := fun hy => hx (reach_mem hy (reach_symm h))
    simp [activeLabel,hx,hy]

theorem activeLabel_mass (ν : Configuration A → ℝ) (k : ℕ) (z₀ : {z // 0 < ν z})
    (hν : ∀ z, 0 ≤ ν z) (j : ActiveClass ν k) : 0 < sliceMass (activeLabel ν k z₀) ν j := by
  obtain ⟨x,hx,he⟩ := j.property
  have hj : activeLabel ν k z₀ x = j := Subtype.ext (by simpa [activeLabel,hx] using he)
  unfold sliceMass
  apply lt_of_lt_of_le hx
  calc
    ν x = (if activeLabel ν k z₀ x = j then ν x else 0) := by rw [if_pos hj]
    _ ≤ _ := Finset.single_le_sum (f := fun y => if activeLabel ν k z₀ y = j then ν y else 0)
      (fun y _ => by split <;> simp_all [hν]) (mem_univ x)

theorem canonical_block_cost (ν : Configuration A → ℝ) (hν : ∀ z, 0 ≤ ν z)
    (h1 : ∑ z, ν z = 1) (k : ℕ) (hk : 1 ≤ k) (z₀ : {z // 0 < ν z}) :
    let c := activeLabel ν k z₀
    blockCost k ν = entropy (sliceMass c ν) + ∑ j, sliceMass c ν j * blockCost k (conditionalMass c ν j) :=
  block_cost_split k hk ν hν h1 _ (activeLabel_invariant ν k z₀) (activeLabel_mass ν k z₀ hν)

theorem canonical_block_posterior (ν : Configuration A → ℝ) (k : ℕ) (z₀ : {z // 0 < ν z})
    (G : Generator (BlockAllowed k) ν) {H Y : Type} [Fintype H] [DecidableEq H]
    [Fintype Y] [DecidableEq Y] :
    ∃ ct : Fin G.n → ActiveClass ν k, ∀ (history : Configuration A → H) (h : H)
      (next : Configuration A → Y),
      let w := childWeight history G.w G.Q h
      let q := childRow history G.Q h
      let r := observationRows next q
      (∀ t x, w t * q t x ≠ 0 → activeLabel ν k z₀ x = ct t) ∧
      generatorInfo w r = generatorInfo (sliceMass ct w) (coarsenedRows ct w r) +
        ∑ j, sliceMass ct w j * generatorInfo (conditionalMass ct w j) r := by
  obtain ⟨ct,hct⟩ := block_generator_common k ν _ (activeLabel_invariant ν k z₀) G
  refine ⟨ct, ?_⟩
  intro history h next
  exact ⟨child_common_support history G.w G.Q _ ct hct h,
    finite_latent_info_chain ct _ _ (child_weight_nonnegative history G.w G.Q
      G.w_nonneg G.Q_nonneg h)⟩
end
end Nightfall.GEv6.BlockProductSupport
