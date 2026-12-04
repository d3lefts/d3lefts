import GEBlockMaximal
import GEBlockConditioning

/-! Frozen §8.2: use the actual support-component quotient for the varying
block-product cost and the complete adaptive drift split. -/
namespace Nightfall.GEv6.BlockProductSupport
open Finset Nightfall.GEv6 Nightfall.GEv6.SupportCommon

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

abbrev BlockPositive (nu : (∀ i,A i) → ℝ) := {x // 0 < nu x}

def blockSupportSetoid (k : ℕ) (nu : (∀ i,A i) → ℝ) : Setoid (BlockPositive nu) where
  r x y := Relation.ReflTransGen (Edge {z | 0 < nu z} k) x.val y.val
  iseqv := ⟨fun _ => .refl,fun h => reach_symm h,fun h h' => h.trans h'⟩

abbrev BlockD (k : ℕ) (nu : (∀ i,A i) → ℝ) := Quotient (blockSupportSetoid k nu)

noncomputable local instance (k : ℕ) (nu : (∀ i,A i) → ℝ) : Fintype (BlockD k nu) := by
  classical
  exact Fintype.ofFinite _

noncomputable local instance (k : ℕ) (nu : (∀ i,A i) → ℝ) : DecidableEq (BlockD k nu) :=
  Classical.decEq _

noncomputable def blockDLabel (k : ℕ) (nu : (∀ i,A i) → ℝ) (x₀ : BlockPositive nu)
    (x : ∀ i,A i) : BlockD k nu := by
  classical
  exact if h : 0 < nu x then Quotient.mk _ ⟨x,h⟩ else Quotient.mk _ x₀

theorem block_dLabel_on_support (k : ℕ) (nu : (∀ i,A i) → ℝ) (x₀ : BlockPositive nu)
    (x : ∀ i,A i) (hx : 0 < nu x) :
    blockDLabel k nu x₀ x = Quotient.mk (blockSupportSetoid k nu) ⟨x,hx⟩ := by
  unfold blockDLabel
  rw [dif_pos hx]

theorem block_dLabel_reach (k : ℕ) (nu : (∀ i,A i) → ℝ) (x₀ : BlockPositive nu)
    {x y : ∀ i,A i} (h : Relation.ReflTransGen (Edge {z | 0 < nu z} k) x y) :
    blockDLabel k nu x₀ x = blockDLabel k nu x₀ y := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    refine ih.trans ?_
    rw [block_dLabel_on_support k nu x₀ b hbc.1,
      block_dLabel_on_support k nu x₀ c hbc.2.1]
    exact Quotient.sound (.single hbc)

theorem block_dLabel_positive_mass (k : ℕ) (nu : (∀ i,A i) → ℝ) (hnu : ∀ x, 0 ≤ nu x)
    (x₀ : BlockPositive nu) (j : BlockD k nu) : 0 < sliceMass (blockDLabel k nu x₀) nu j := by
  classical
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective j
  have hx := block_dLabel_on_support k nu x₀ x.val x.prop
  unfold sliceMass
  have hle := Finset.single_le_sum
    (f := fun y => if blockDLabel k nu x₀ y = Quotient.mk (blockSupportSetoid k nu) x then nu y else 0)
    (fun y _ => by split <;> simp [hnu y]) (Finset.mem_univ x.val)
  rw [if_pos hx] at hle
  exact x.prop.trans_le hle

theorem manuscript_block_core (k : ℕ) (hk : 1 ≤ k)
    (nu : (∀ i,A i) → ℝ) (hnu : ∀ x, 0 ≤ nu x) (hnu1 : ∑ x, nu x = 1)
    (x₀ : BlockPositive nu) :
    (∀ {Z : Type} (F : (∀ i,A i) → Z),
      (∀ G : Generator (BlockAllowed k) nu, ∃ ct : Fin G.n → Z,
        ∀ t x, G.w t * G.Q t x ≠ 0 → F x = ct t) ↔
      (∀ x y : BlockPositive nu, blockDLabel k nu x₀ x.val = blockDLabel k nu x₀ y.val →
        F x.val = F y.val)) ∧
    blockCost k nu = entropy (sliceMass (blockDLabel k nu x₀) nu) +
      ∑ j, sliceMass (blockDLabel k nu x₀) nu j *
        blockCost k (conditionalMass (blockDLabel k nu x₀) nu j) := by
  classical
  refine ⟨?_,block_cost_split k hk nu hnu hnu1 (blockDLabel k nu x₀)
    (fun _ _ h => block_dLabel_reach k nu x₀ h) (block_dLabel_positive_mass k nu hnu x₀)⟩
  intro Z F
  rw [all_block_generators_common_iff k hk nu hnu hnu1 F,common_iff_component_invariant]
  constructor
  · intro hh x y he
    rw [block_dLabel_on_support k nu x₀ x.val x.prop,
      block_dLabel_on_support k nu x₀ y.val y.prop] at he
    exact hh x.val x.prop y.val (Quotient.exact he)
  · intro hh x hx y hy
    have hy' := reach_mem hx hy
    exact hh ⟨x,hx⟩ ⟨y,hy'⟩ (block_dLabel_reach k nu x₀ hy)

theorem manuscript_block_posterior_drift (k : ℕ) (nu : (∀ i,A i) → ℝ) (x₀ : BlockPositive nu)
    (G : Generator (BlockAllowed k) nu) {H Y : Type} [Fintype H] [DecidableEq H]
    [Fintype Y] [DecidableEq Y] :
    ∃ ct : Fin G.n → BlockD k nu, ∀ (history : (∀ i,A i) → H) (h : H)
      (next : (∀ i,A i) → Y),
      let w := childWeight history G.w G.Q h
      let q := childRow history G.Q h
      let r := observationRows next q
      (∀ t x, w t * q t x ≠ 0 → blockDLabel k nu x₀ x = ct t) ∧
      generatorInfo w r = generatorInfo (sliceMass ct w) (coarsenedRows ct w r) +
        ∑ j, sliceMass ct w j * generatorInfo (conditionalMass ct w j) r := by
  classical
  obtain ⟨ct,hct⟩ := block_generator_common k nu (blockDLabel k nu x₀)
    (fun _ _ h => block_dLabel_reach k nu x₀ h) G
  refine ⟨ct,?_⟩
  intro history h next
  exact ⟨child_common_support history G.w G.Q _ ct hct h,
    finite_latent_info_chain ct _ _ (child_weight_nonnegative history G.w G.Q
      G.w_nonneg G.Q_nonneg h)⟩

end Nightfall.GEv6.BlockProductSupport
