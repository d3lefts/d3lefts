import GESupportCommon

/-! §8.2. Block labels may depend on the latent. For each fixed latent,
actual nonnegative block factors on a heterogeneous finite product
have a support connected by moves of size at most k. -/
namespace Nightfall.GEv6.BlockProductSupport
open Finset Nightfall.GEv6.SupportCommon

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {A : ι → Type*}
  [∀ i, DecidableEq (A i)]

/-- Replace exactly the blocks in S by their values in y. -/
def blockHybrid (blk : ι → β) (S : Finset β)
    (x y : ∀ i, A i) : ∀ i, A i :=
  fun i => if blk i ∈ S then y i else x i

theorem blockHybrid_positive (blk : ι → β)
    (q : β → (∀ i, A i) → ℝ) (hq : ∀ b z, 0 ≤ q b z)
    (hloc : ∀ b z z', (∀ i, blk i = b → z i = z' i) → q b z = q b z')
    {x y : ∀ i, A i} (hx : 0 < ∏ b, q b x) (hy : 0 < ∏ b, q b y)
    (S : Finset β) : 0 < ∏ b, q b (blockHybrid blk S x y) := by
  have pos_of : ∀ z, 0 < ∏ b, q b z → ∀ b, 0 < q b z := by
    intro z hz b
    rcases (hq b z).lt_or_eq with h | h
    · exact h
    · exact absurd (Finset.prod_eq_zero (Finset.mem_univ b) h.symm) hz.ne'
  apply Finset.prod_pos
  intro b _
  by_cases hb : b ∈ S
  · rw [hloc b (blockHybrid blk S x y) y (fun i hi => by simp [blockHybrid,hi,hb])]
    exact pos_of y hy b
  · rw [hloc b (blockHybrid blk S x y) x (fun i hi => by simp [blockHybrid,hi,hb])]
    exact pos_of x hx b

/-- A product support is contained in one connected component of the
actual ambient support. This explicitly constructs a sequence of hybrids
by inserting one block at a time. -/
theorem blockProduct_reach (Ω : Set (∀ i, A i)) (k : ℕ)
    (blk : ι → β) (hsize : ∀ b, (univ.filter (fun i => blk i = b)).card ≤ k)
    (q : β → (∀ i, A i) → ℝ) (hq : ∀ b z, 0 ≤ q b z)
    (hloc : ∀ b z z', (∀ i, blk i = b → z i = z' i) → q b z = q b z')
    (hsupp : ∀ z, 0 < ∏ b, q b z → z ∈ Ω)
    {x y : ∀ i, A i} (hx : 0 < ∏ b, q b x) (hy : 0 < ∏ b, q b y) :
    Relation.ReflTransGen (Edge Ω k) x y := by
  classical
  have hmem (S : Finset β) : blockHybrid blk S x y ∈ Ω :=
    hsupp _ (blockHybrid_positive blk q hq hloc hx hy S)
  have hpath (S : Finset β) :
      Relation.ReflTransGen (Edge Ω k) x (blockHybrid blk S x y) := by
    induction S using Finset.induction_on with
    | empty =>
      have he : blockHybrid blk ∅ x y = x := by
        funext i
        simp [blockHybrid]
      rw [he]
      exact Relation.ReflTransGen.refl
    | @insert b S hb ih =>
      apply ih.tail
      apply edge_of_agree (S := univ.filter (fun i => blk i = b)) (hsize b)
        (hmem S) (hmem (insert b S))
      intro i hi
      have hne : blk i ≠ b := by
        intro he
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,he⟩)
      simp [blockHybrid,Finset.mem_insert,hne]
  have he : blockHybrid blk univ x y = y := by
    funext i
    simp [blockHybrid]
  rw [← he]
  exact hpath univ

/-- Every statistic common to all complement views is constant on each
positive block-product support, even if the partition is selected anew
for each latent. -/
theorem common_constant_on_blockProduct {κ : Type*}
    (Ω : Set (∀ i, A i)) (k : ℕ) (F : (∀ i, A i) → κ)
    (hF : CommonToViews Ω k F)
    (blk : ι → β) (hsize : ∀ b, (univ.filter (fun i => blk i = b)).card ≤ k)
    (q : β → (∀ i, A i) → ℝ) (hq : ∀ b z, 0 ≤ q b z)
    (hloc : ∀ b z z', (∀ i, blk i = b → z i = z' i) → q b z = q b z')
    (hsupp : ∀ z, 0 < ∏ b, q b z → z ∈ Ω)
    {x y : ∀ i, A i} (hx : 0 < ∏ b, q b x) (hy : 0 < ∏ b, q b y) :
    F x = F y :=
  (common_iff_component_invariant F).mp hF x (hsupp x hx) y
    (blockProduct_reach Ω k blk hsize q hq hloc hsupp hx hy)

end Nightfall.GEv6.BlockProductSupport
