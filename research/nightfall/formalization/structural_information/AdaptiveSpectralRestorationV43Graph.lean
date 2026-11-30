import AdaptiveSpectralRestorationV43Matroid
import AdaptiveSpectralRestorationCorollaries

/-! Actual finite graph components are quotients by reachability using
unremoved edges. Rank-nullity gives the cut-rank formula for connected
or disconnected graphs. All vertex partitions are encoded by maps to V. -/
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset Classical
variable {ι V W : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype V] [DecidableEq V] [Nonempty V]

inductive RemainingReach (src dst : ι → V) (A : Finset ι) : V → V → Prop
  | refl (v : V) : RemainingReach src dst A v v
  | edge (e : ι) (he : e∉A) : RemainingReach src dst A (src e) (dst e)
  | symm {u v : V} : RemainingReach src dst A u v → RemainingReach src dst A v u
  | trans {u v w : V} : RemainingReach src dst A u v → RemainingReach src dst A v w → RemainingReach src dst A u w

theorem reach_preserves (src dst : ι → V) (A : Finset ι) (f : V → W)
    (hf : ∀ e,e∉A → f (src e)=f (dst e))
    {u v : V} (h : RemainingReach src dst A u v) : f u=f v := by
  induction h with
  | refl v => rfl
  | edge e he => exact hf e he
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem reach_antitone (src dst : ι → V) (A B : Finset ι) (hAB : A⊆B)
    {u v : V} (h : RemainingReach src dst B u v) : RemainingReach src dst A u v := by
  induction h with
  | refl v => exact RemainingReach.refl v
  | edge e he => exact RemainingReach.edge e (fun ha => he (hAB ha))
  | symm _ ih => exact RemainingReach.symm ih
  | trans _ _ ih₁ ih₂ => exact RemainingReach.trans ih₁ ih₂

def remainingSetoid (src dst : ι → V) (A : Finset ι) : Setoid V :=
  { r := RemainingReach src dst A
    iseqv := ⟨RemainingReach.refl,RemainingReach.symm,RemainingReach.trans⟩ }

abbrev GraphComponents (src dst : ι → V) (A : Finset ι) :=
  Quotient (remainingSetoid src dst A)

def componentOf (src dst : ι → V) (A : Finset ι) (v : V) : GraphComponents src dst A :=
  Quotient.mk _ v

theorem componentOf_surj (src dst : ι → V) (A : Finset ι) :
    Function.Surjective (componentOf src dst A) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro v
  exact ⟨v,rfl⟩

noncomputable local instance graphComponentsFintype (src dst : ι → V) (A : Finset ι) :
    Fintype (GraphComponents src dst A) :=
  Fintype.ofSurjective (componentOf src dst A) (componentOf_surj src dst A)

noncomputable def componentCount (src dst : ι → V) (A : Finset ι) : ℕ :=
  Fintype.card (GraphComponents src dst A)

theorem componentOf_edge (src dst : ι → V) (A : Finset ι) (e : ι) (he : e∉A) :
    componentOf src dst A (src e)=componentOf src dst A (dst e) :=
  Quotient.sound (RemainingReach.edge e he)

def componentForget (src dst : ι → V) (A B : Finset ι) (hAB : A⊆B) :
    GraphComponents src dst B → GraphComponents src dst A :=
  Quotient.lift (componentOf src dst A) (fun _ _ h => Quotient.sound (reach_antitone src dst A B hAB h))

theorem componentForget_surj (src dst : ι → V) (A B : Finset ι) (hAB : A⊆B) :
    Function.Surjective (componentForget src dst A B hAB) := by
  intro j
  obtain ⟨v,rfl⟩ := componentOf_surj src dst A j
  exact ⟨componentOf src dst B v,rfl⟩

theorem componentCount_mono (src dst : ι → V) (A B : Finset ι) (hAB : A⊆B) :
    componentCount src dst A ≤ componentCount src dst B :=
  Fintype.card_le_of_surjective _ (componentForget_surj src dst A B hAB)

/-- Map binary labels of the actual components of G-A to cuts supported on A. -/
def componentCutMap (src dst : ι → V) (A : Finset ι) :
    (GraphComponents src dst A → K) →ₗ[K] supported (cutCode src dst) A where
  toFun := fun f =>
    ⟨cutMap src dst (fun v => f (componentOf src dst A v)),
      ⟨LinearMap.mem_range.mpr ⟨_,rfl⟩,fun e he => by
        change f (componentOf src dst A (src e))-f (componentOf src dst A (dst e))=0
        rw [componentOf_edge src dst A e he,sub_self]⟩⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    exact (cutMap src dst).map_add _ _
  map_smul' := by
    intro c f
    apply Subtype.ext
    exact (cutMap src dst).map_smul c _

theorem componentCutMap_surj (src dst : ι → V) (A : Finset ι) :
    Function.Surjective (componentCutMap src dst A) := by
  intro w
  obtain ⟨f,hf⟩ := LinearMap.mem_range.mp w.property.1
  have he (e : ι) (hn : e∉A) : f (src e)=f (dst e) := by
    apply sub_eq_zero.mp
    change cutMap src dst f e=0
    rw [hf]
    exact w.property.2 e hn
  let g : GraphComponents src dst A → K :=
    Quotient.lift f (fun _ _ h => reach_preserves src dst A f he h)
  refine ⟨g,?_⟩
  apply Subtype.ext
  exact hf

/-- Kernel is precisely the binary functions on the components before deletion. -/
def componentKernelMap (src dst : ι → V) (A : Finset ι) :
    (GraphComponents src dst ∅ → K) →ₗ[K] LinearMap.ker (componentCutMap src dst A) where
  toFun := fun f => ⟨fun j => f (componentForget src dst ∅ A (Finset.empty_subset _) j),by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    ext e
    change f (componentOf src dst ∅ (src e))-f (componentOf src dst ∅ (dst e))=0
    rw [componentOf_edge src dst ∅ e (by simp),sub_self]⟩
  map_add' := by intro f g; rfl
  map_smul' := by intro c f; rfl

theorem componentKernelMap_bijective (src dst : ι → V) (A : Finset ι) :
    Function.Bijective (componentKernelMap src dst A) := by
  constructor
  · intro f g h
    funext j
    obtain ⟨q,hq⟩ := componentForget_surj src dst ∅ A (Finset.empty_subset _) j
    have he := congrFun (congrArg Subtype.val h) q
    change f (componentForget src dst ∅ A (Finset.empty_subset _) q)=
      g (componentForget src dst ∅ A (Finset.empty_subset _) q) at he
    rwa [hq] at he
  · intro g
    have hg := LinearMap.mem_ker.mp g.property
    let f : V → K := fun v => g.val (componentOf src dst A v)
    have he (e : ι) (_ : e∉(∅:Finset ι)) : f (src e)=f (dst e) := by
      apply sub_eq_zero.mp
      exact congrFun (congrArg Subtype.val hg) e
    let f0 : GraphComponents src dst ∅ → K :=
      Quotient.lift f (fun _ _ h => reach_preserves src dst ∅ f he h)
    refine ⟨f0,?_⟩
    apply Subtype.ext
    funext j
    obtain ⟨v,rfl⟩ := componentOf_surj src dst A j
    rfl

theorem cut_rank_components (src dst : ι → V) (A : Finset ι) :
    dualRank (cutCode src dst) A + componentCount src dst ∅ = componentCount src dst A := by
  classical
  let F := componentCutMap src dst A
  let G := componentKernelMap src dst A
  have hG := componentKernelMap_bijective src dst A
  have hker := le_antisymm (G.finrank_le_finrank_of_surjective hG.2)
    (G.finrank_le_finrank_of_injective hG.1)
  have hr := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (componentCutMap_surj src dst A),hker] at hr
  simpa [dualRank,componentCount,Module.finrank_pi,F] using hr

def GraphConnected (src dst : ι → V) : Prop :=
  ∀ u v : V,RemainingReach src dst ∅ u v

theorem graphConnected_count (src dst : ι → V) (h : GraphConnected src dst) :
    componentCount src dst ∅=1 := by
  classical
  let root : V := Classical.choice inferInstance
  have hs : Function.Surjective (fun _ : Unit => componentOf src dst ∅ root) := by
    intro q
    obtain ⟨v,rfl⟩ := componentOf_surj src dst ∅ q
    exact ⟨(),Quotient.sound (h root v)⟩
  have hle := Fintype.card_le_of_surjective _ hs
  have hpos : 0 < Fintype.card (GraphComponents src dst ∅) := Fintype.card_pos_iff.mpr ⟨componentOf src dst ∅ root⟩
  unfold componentCount
  simpa using (show Fintype.card (GraphComponents src dst ∅)=1 by
    simpa using le_antisymm (show Fintype.card (GraphComponents src dst ∅)≤1 by simpa using hle) hpos)

theorem connected_cut_rank (src dst : ι → V) (hc : GraphConnected src dst) (A : Finset ι) :
    dualRank (cutCode src dst) A + 1=componentCount src dst A := by
  rw [← graphConnected_count src dst hc]
  exact cut_rank_components src dst A

def partitionCross (src dst : ι → V) (f : V → V) : Finset ι :=
  univ.filter (fun e => f (src e)≠f (dst e))

def partitionCount (f : V → V) : ℕ := ((univ : Finset V).image f).card

/-- Any partition constant on unremoved edges has at most as many classes
as the actual connected components of the remaining graph. -/
theorem partition_count_le_components (src dst : ι → V) (A : Finset ι) (f : V → V)
    (hf : ∀ e,e∉A → f (src e)=f (dst e)) :
    partitionCount f≤componentCount src dst A := by
  classical
  let J := ↥((univ : Finset V).image f)
  let g : V → J := fun v => ⟨f v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩
  let F : GraphComponents src dst A → J := Quotient.lift g
    (fun u v h => Subtype.ext (reach_preserves src dst A f hf h))
  have hs : Function.Surjective F := by
    intro j
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp j.property
    exact ⟨componentOf src dst A v,Subtype.ext hv⟩
  have hh := Fintype.card_le_of_surjective F hs
  change Fintype.card ↥((univ : Finset V).image f) ≤ Fintype.card (GraphComponents src dst A) at hh
  rw [Fintype.card_coe] at hh
  exact hh

theorem components_partition (src dst : ι → V) (A : Finset ι) :
    ∃ f : V → V, partitionCount f=componentCount src dst A ∧ partitionCross src dst f⊆A := by
  classical
  let rep : GraphComponents src dst A → V := fun j => (componentOf_surj src dst A j).choose
  have hrep (j : GraphComponents src dst A) : componentOf src dst A (rep j)=j :=
    (componentOf_surj src dst A j).choose_spec
  let f : V → V := fun v => rep (componentOf src dst A v)
  have hf : ∀ e,e∉A → f (src e)=f (dst e) := fun e he => congrArg rep (componentOf_edge src dst A e he)
  refine ⟨f,?_,?_⟩
  · let J := ↥((univ : Finset V).image f)
    let g : GraphComponents src dst A → J := fun j => ⟨rep j,Finset.mem_image.mpr
      ⟨rep j,Finset.mem_univ _,by change rep (componentOf src dst A (rep j))=rep j; rw [hrep]⟩⟩
    have hin : Function.Injective g := by
      intro j k h
      have he : rep j=rep k := congrArg Subtype.val h
      have hh := congrArg (componentOf src dst A) he
      rwa [hrep,hrep] at hh
    have hcard := Fintype.card_le_of_injective g hin
    have hcard' : componentCount src dst A≤partitionCount f := by
      change Fintype.card (GraphComponents src dst A) ≤ Fintype.card ↥((univ : Finset V).image f) at hcard
      rw [Fintype.card_coe] at hcard
      exact hcard
    exact le_antisymm (partition_count_le_components src dst A f hf) hcard'
  · intro e he
    by_contra hn
    exact (Finset.mem_filter.mp he).2 (hf e hn)

/-- The threshold form of reciprocal graph strength. For a connected
graph with at least two vertices this is exactly sigma(G) >= L iff
rho(cut(G)) <= 1/L. The partition bound excludes no valid partitions:
one-class partitions have zero required boundary. -/
theorem graph_strength_density (src dst : ι → V) (L : ℝ) (hL : 0<L)
    (hc : GraphConnected src dst) :
    (∀ f : V → V,L*((partitionCount f:ℝ)-1)≤(partitionCross src dst f).card) ↔
    (∀ A : Finset ι,(dualRank (cutCode src dst) A:ℝ)≤(A.card:ℝ)/L) := by
  classical
  constructor
  · intro h A
    obtain ⟨f,hf,hcross⟩ := components_partition src dst A
    have hpart := h f
    have hr : (dualRank (cutCode src dst) A:ℝ)+1=(componentCount src dst A:ℝ) := by
      exact_mod_cast connected_cut_rank src dst hc A
    have hcard : ((partitionCross src dst f).card:ℝ)≤A.card := by
      exact_mod_cast Finset.card_le_card hcross
    rw [hf] at hpart
    apply (le_div_iff₀ hL).mpr
    nlinarith
  · intro h f
    let A := partitionCross src dst f
    have hf : ∀ e,e∉A → f (src e)=f (dst e) := by
      intro e he
      by_contra hn
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    have hcard := partition_count_le_components src dst A f hf
    have hr := connected_cut_rank src dst hc A
    have hp : (partitionCount f:ℝ)≤(dualRank (cutCode src dst) A:ℝ)+1 := by
      exact_mod_cast (show partitionCount f≤dualRank (cutCode src dst) A+1 by omega)
    have hm := mul_le_mul_of_nonneg_left (show (partitionCount f:ℝ)-1≤dualRank (cutCode src dst) A by linarith) hL.le
    have hh := (le_div_iff₀ hL).mp (h A)
    change L*((partitionCount f:ℝ)-1)≤(A.card:ℝ)
    nlinarith

/-- Cut-rank density from a connected spanning edge family. The exact
component argument also applies to parallel edges. -/
theorem connected_partition_cross_lower (src dst : ι → V) (hc : GraphConnected src dst) (f : V → V) :
    partitionCount f≤(partitionCross src dst f).card+1 := by
  let A := partitionCross src dst f
  have hf : ∀ e,e∉A → f (src e)=f (dst e) := by
    intro e he
    by_contra hn
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  have h1 := partition_count_le_components src dst A f hf
  have h2 := connected_cut_rank src dst hc A
  have h3 := supported_rank_le_card (cutCode src dst) A
  change partitionCount f ≤ A.card+1
  omega

set_option pp.fullNames true
#print axioms cut_rank_components
#print axioms connected_cut_rank
#print axioms partition_count_le_components
#print axioms components_partition
#print axioms graph_strength_density
#print axioms connected_partition_cross_lower
end Nightfall.AdaptiveSpectralRestoration
