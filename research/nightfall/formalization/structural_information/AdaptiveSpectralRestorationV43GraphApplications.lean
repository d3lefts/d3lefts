import AdaptiveSpectralRestorationV43Graph
import AdaptiveSpectralRestorationV4Quadratic

/-! Actual spanning connected edge families, residual decomposition over
vertex components after exceptional coordinates, and sharp quadratic prefix budgets. -/
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset Classical
variable {ι V J : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype V] [DecidableEq V] [Nonempty V] [Fintype J] [DecidableEq J]

theorem spanning_partition_cross_lower (src dst : ι → V) (T : Finset ι)
    (hc : GraphConnected (fun e : ↥T => src e.val) (fun e : ↥T => dst e.val))
    (f : V → V) :
    partitionCount f  ≤  (T.filter (fun e => f (src e) ≠ f (dst e))).card+1 := by
  classical
  let X := partitionCross (fun e : ↥T => src e.val) (fun e : ↥T => dst e.val) f
  let emb : ↥T ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  have he : X.map emb=T.filter (fun e => f (src e) ≠ f (dst e)) := by
    ext e
    constructor
    · intro he
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_filter.mpr ⟨z.property,(Finset.mem_filter.mp hz).2⟩
    · intro he
      obtain ⟨heT,hcross⟩ := Finset.mem_filter.mp he
      exact Finset.mem_map.mpr ⟨⟨e,heT⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcross⟩,rfl⟩
  have hh := connected_partition_cross_lower (fun e : ↥T => src e.val) (fun e : ↥T => dst e.val) hc f
  change partitionCount f ≤ X.card+1 at hh
  rw [← he,Finset.card_map]
  exact hh

theorem spanning_packing_strength (src dst : ι → V) (T : J → Finset ι)
    (hconn : ∀ j,GraphConnected (fun e : ↥(T j) => src e.val) (fun e : ↥(T j) => dst e.val))
    (hdis : ∀ j k,j ≠ k → Disjoint (T j) (T k))
    (f : V → V) :
    (Fintype.card J:ℝ)*((partitionCount f:ℝ)-1) ≤ (partitionCross src dst f).card := by
  classical
  let B : J → Finset ι := fun j => (T j).filter (fun e => f (src e) ≠ f (dst e))
  let F : (Σ j : J, ↥(B j)) → ↥(partitionCross src dst f) :=
    fun x => ⟨x.2.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp x.2.property).2⟩⟩
  have hin : Function.Injective F := by
    rintro ⟨j,x⟩ ⟨k,y⟩ he
    have hv : x.val=y.val := congrArg Subtype.val he
    by_cases hj : j=k
    · subst k
      have hh : x=y := Subtype.ext hv
      subst y
      rfl
    · exfalso
      exact (Finset.disjoint_left.mp (hdis j k hj)) (Finset.mem_filter.mp x.property).1
        (hv.symm ▸ (Finset.mem_filter.mp y.property).1)
  have hc := Fintype.card_le_of_injective F hin
  have hcard : (∑ j,(B j).card) ≤ (partitionCross src dst f).card := by
    simpa [Fintype.card_sigma] using hc
  have hcardR : (∑ j,((B j).card:ℝ)) ≤ (partitionCross src dst f).card := by exact_mod_cast hcard
  have hs : (∑ j : J,((partitionCount f:ℝ)-1)) ≤ ∑ j,((B j).card:ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    have hh := spanning_partition_cross_lower src dst (T j) (hconn j) f
    have hr : (partitionCount f:ℝ) ≤ ((B j).card:ℝ)+1 := by exact_mod_cast hh
    linarith
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  exact hs.trans hcardR

section Components
variable (src dst : ι → V) (S : Finset ι) (P : V → J)

def componentVertices (j : J) : Finset V := univ.filter (fun v => P v=j)

def componentEdges (j : J) : Finset ι := univ.filter (fun e => e ∉ S ∧ P (src e)=j)

def componentSrc (j : J) (e : ↥(componentEdges src S P j)) : ↥(componentVertices P j) :=
  ⟨src e.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp e.property).2.2⟩⟩

def componentDst (hwithin : ∀ e,e ∉ S → P (src e)=P (dst e))
    (j : J) (e : ↥(componentEdges src S P j)) : ↥(componentVertices P j) :=
  ⟨dst e.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (hwithin e.val (Finset.mem_filter.mp e.property).2.1).symm.trans (Finset.mem_filter.mp e.property).2.2⟩⟩

def componentRead (B : Finset ι) (j : J) : Finset ↥(componentEdges src S P j) :=
  univ.filter (fun e => e.val ∈ B)

theorem component_read_sum (B : Finset ι) :
    (∑ j,(componentRead src S P B j).card) ≤ B.card := by
  classical
  let F : (Σ j : J, ↥(componentRead src S P B j)) → ↥B :=
    fun x => ⟨x.2.val.val,(Finset.mem_filter.mp x.2.property).2⟩
  have hin : Function.Injective F := by
    rintro ⟨j,x⟩ ⟨k,y⟩ he
    have hv : x.val.val=y.val.val := congrArg Subtype.val he
    have hj := (Finset.mem_filter.mp x.val.property).2.2
    have hk := (Finset.mem_filter.mp y.val.property).2.2
    have heq : j=k := by rw [← hj,← hk,hv]
    subst k
    have hxy : x=y := Subtype.ext (Subtype.ext hv)
    subst y
    rfl
  simpa [Fintype.card_sigma] using Fintype.card_le_of_injective F hin

theorem restrict_component_residual (hwithin : ∀ e,e ∉ S → P (src e)=P (dst e))
    (B : Finset ι) (w : supported (residual (cutCode src dst) S) B) (j : J) :
    (fun e : ↥(componentEdges src S P j) => w.val e.val) ∈ 
      supported (cutCode (componentSrc src S P j) (componentDst src dst S P hwithin j))
        (componentRead src S P B j) := by
  obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp w.property.1
  obtain ⟨f,hf⟩ := LinearMap.mem_range.mp hv
  refine ⟨LinearMap.mem_range.mpr ⟨fun v => f v.val,?_⟩,?_⟩
  · ext e
    have hne := (Finset.mem_filter.mp e.property).2.1
    have h := congrFun he e.val
    rw [eraseRead_apply,if_neg hne] at h
    have hh := congrFun hf e.val
    exact hh.trans h
  · intro e he
    exact w.property.2 e.val (fun hb => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩))

/-- The bridge-prefix case needs only disjoint internal vertex components;
the exceptional edges may be arbitrary. Actual residual cut words inject
into the product of the supported internal cut spaces. -/
theorem residual_component_density
    (hwithin : ∀ e,e ∉ S → P (src e)=P (dst e)) (L : ℝ) (hL : 0<L)
    (hlocal : ∀ j (A : Finset ↥(componentEdges src S P j)),
      (dualRank (cutCode (componentSrc src S P j) (componentDst src dst S P hwithin j)) A:ℝ) ≤ (A.card:ℝ)/L) :
    DensityFeasible (cutCode src dst) L S := by
  classical
  intro B _
  let U := supported (residual (cutCode src dst) S) B
  let W (j : J) := supported (cutCode (componentSrc src S P j)
    (componentDst src dst S P hwithin j)) (componentRead src S P B j)
  let F : U →ₗ[K] ((j : J) → W j) :=
    { toFun := fun w j => ⟨fun e => w.val e.val,restrict_component_residual src dst S P hwithin B w j⟩
      map_add' := by intro v w; rfl
      map_smul' := by intro c v; rfl }
  have hin : Function.Injective F := by
    intro v w he
    apply Subtype.ext
    ext e
    by_cases h : e ∈ S
    · rw [residual_zero_read v.property.1 e h,residual_zero_read w.property.1 e h]
    · let j := P (src e)
      let ee : ↥(componentEdges src S P j) := ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,rfl⟩⟩
      exact congrFun (congrArg Subtype.val (congrFun he j)) ee
  have hdim := F.finrank_le_finrank_of_injective hin
  have hd : dualRank (residual (cutCode src dst) S) B ≤ 
      ∑ j,dualRank (cutCode (componentSrc src S P j) (componentDst src dst S P hwithin j))
        (componentRead src S P B j) := by
    rw [Module.finrank_pi_fintype] at hdim
    exact hdim
  have hdr : (dualRank (residual (cutCode src dst) S) B:ℝ) ≤ 
      ∑ j,(dualRank (cutCode (componentSrc src S P j) (componentDst src dst S P hwithin j))
        (componentRead src S P B j):ℝ) := by exact_mod_cast hd
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ (univ:Finset J)) => hlocal j (componentRead src S P B j))
  rw [← Finset.sum_div] at hh
  have hc : (∑ j,((componentRead src S P B j).card:ℝ)) ≤ B.card := by exact_mod_cast component_read_sum src S P B
  exact hdr.trans (hh.trans (div_le_div_of_nonneg_right hc hL.le))

theorem component_strength_feasible (hwithin : ∀ e,e ∉ S → P (src e)=P (dst e))
    (hsurj : Function.Surjective P) (L : ℝ) (hL : 0<L)
    (hconn : ∀ j,GraphConnected (componentSrc src S P j) (componentDst src dst S P hwithin j))
    (hstrength : ∀ j (f : ↥(componentVertices P j) → ↥(componentVertices P j)),
      L*((partitionCount f:ℝ)-1) ≤ (partitionCross (componentSrc src S P j)
        (componentDst src dst S P hwithin j) f).card) :
    DensityFeasible (cutCode src dst) L S := by
  apply residual_component_density src dst S P hwithin L hL
  intro j
  obtain ⟨v,hv⟩ := hsurj j
  letI : Nonempty ↥(componentVertices P j) := ⟨⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩⟩
  exact (graph_strength_density (componentSrc src S P j) (componentDst src dst S P hwithin j) L hL (hconn j)).1 (hstrength j)

end Components

theorem variable_quadratic_exceptional_prefix_error
    (C : Submodule K (Word ι)) (a : Coeff ι) (m : ℕ) (hm : 2  ≤  m)
    (hdeg : degreeLE a 2) (hb : ∀ x,0  ≤  poly a x ∧ poly a x  ≤  1)
    (hlaw : InfluenceLaw ι 2 (4/105.42) 2) (tau L : ℝ) (htau : 0 < tau)
    (hL : 0 < L) (hLc : 2+2/(m:ℝ) < L) (S : Finset ι)
    (hfeas : DensityFeasible (annihilator C) L S) :
    let c : ℝ := 2+2/(m:ℝ)
    let t := ⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊
    ∃ T : QueryTree ι, (∀ x,
      T.queries x  ≤  S.card+⌊(t:ℝ)/(1-c/L)⌋₊ ∧
      T.queries x  ≤  Fintype.card ι ∧ 0  ≤  T.eval x ∧ T.eval x  ≤  1) ∧
      ∀ p : Word ι → ℝ,(∀ x,0  ≤  p x) → (∑ x,p x)=1 → invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2)  ≤  tau := by
  classical
  dsimp only
  let c : ℝ := 2+2/(m:ℝ)
  let t := ⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊
  obtain ⟨T,hT,hRisk⟩ := variable_quadratic_prefix_error C a m hm hdeg hb hlaw tau htau S
  refine ⟨T,?_,hRisk⟩
  intro x
  obtain ⟨A,hSA,hq,hcost⟩ := (hT x).1
  obtain ⟨B,hdis,hcard,hcharge⟩ := prefix_charge_residual (annihilator C) S A hSA c t hcost
  have hc : 0  ≤  c := (quadratic_mode_charge m hm).1
  have hdens := hfeas B hdis
  have hslack : 0 < 1-c/L := sub_pos.mpr ((div_lt_one hL).mpr hLc)
  have hB : (B.card:ℝ)  ≤  (t:ℝ)/(1-c/L) := by
    have he : c*(1/L)=c/L := by ring
    have hs : 0<1-c*(1/L) := by rwa [he]
    have hch : (B.card:ℝ) ≤ (t:ℝ)+c*dualRank (residual (annihilator C) S) B := by linarith
    have hde : (dualRank (residual (annihilator C) S) B:ℝ) ≤ (1/L)*(B.card:ℝ) := by
      convert hdens using 1 <;> ring
    have hh := density_charge _ _ _ c (1/L) hc hs hch hde
    rwa [he] at hh
  have hfloor := Nat.le_floor hB
  exact ⟨by rw [hq,hcard]; exact Nat.add_le_add_left hfloor _,(hT x).2⟩



theorem graph_component_quadratic_error (src dst : ι → V) (S : Finset ι) (P : V → J)
    (hwithin : ∀ e,e ∉ S → P (src e)=P (dst e)) (hsurj : Function.Surjective P)
    (L : ℝ) (hL : 0<L) (hconn : ∀ j,GraphConnected (componentSrc src S P j) (componentDst src dst S P hwithin j))
    (hstrength : ∀ j (f : ↥(componentVertices P j) → ↥(componentVertices P j)),
      L*((partitionCount f:ℝ)-1) ≤ (partitionCross (componentSrc src S P j)
        (componentDst src dst S P hwithin j) f).card)
    (a : Coeff ι) (m : ℕ) (hm : 2 ≤ m) (hdeg : degreeLE a 2)
    (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (hlaw : InfluenceLaw ι 2 (4/105.42) 2) (tau : ℝ) (htau : 0<tau)
    (hLc : 2+2/(m:ℝ)<L) :
    let c : ℝ := 2+2/(m:ℝ)
    let t := ⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊
    ∃ T : QueryTree ι, (∀ x,
      T.queries x  ≤  min (Fintype.card ι) (S.card+⌊(t:ℝ)/(1-c/L)⌋₊) ∧
      0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ,(∀ x,0 ≤ p x) → (∑ x,p x)=1 → invariantMass (cycleCode src dst) p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  dsimp only
  have hf := component_strength_feasible src dst S P hwithin hsurj L hL hconn hstrength
  have hf' : DensityFeasible (annihilator (cycleCode src dst)) L S := by
    unfold cycleCode
    rwa [annihilator_involutive]
  obtain ⟨T,hT,hR⟩ := variable_quadratic_exceptional_prefix_error (cycleCode src dst)
    a m hm hdeg hb hlaw tau L htau hL hLc S hf'
  exact ⟨T,fun x => ⟨le_min (hT x).2.1 (hT x).1,(hT x).2.2⟩,hR⟩

theorem connected_strength_quadratic_error (src dst : ι → V) (hc : GraphConnected src dst)
    (L : ℝ) (hL : 2<L)
    (hstrength : ∀ f : V → V,L*((partitionCount f:ℝ)-1) ≤ (partitionCross src dst f).card)
    (a : Coeff ι) (m : ℕ) (hm : 2 ≤ m) (hdeg : degreeLE a 2)
    (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1) (hlaw : InfluenceLaw ι 2 (4/105.42) 2)
    (tau : ℝ) (htau : 0<tau) (hLc : 2+2/(m:ℝ)<L) :
    let c : ℝ := 2+2/(m:ℝ)
    let t := ⌈105.42*((m:ℝ)/(2*tau)-2)⌉₊
    ∃ T : QueryTree ι, (∀ x,
      T.queries x  ≤  min (Fintype.card ι) ⌊(t:ℝ)/(1-c/L)⌋₊ ∧
      0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ,(∀ x,0 ≤ p x) → (∑ x,p x)=1 → invariantMass (cycleCode src dst) p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  dsimp only
  have hL' : 0<L := by linarith
  have hd := (graph_strength_density src dst L hL' hc).1 hstrength
  have hslack : (2+2/(m:ℝ))*(1/L)<1 := by
    have he : (2+2/(m:ℝ))*(1/L)=(2+2/(m:ℝ))/L := by ring
    rw [he]
    exact (div_lt_one hL').mpr hLc
  have hden (A : Finset ι) : (dualRank (annihilator (cycleCode src dst)) A:ℝ) ≤ (1/L)*A.card := by
    unfold cycleCode
    rw [annihilator_involutive]
    convert hd A using 1 <;> ring
  obtain ⟨T,hT,hR⟩ := variable_quadratic_density_error (cycleCode src dst) a m hm hdeg hb hlaw tau (1/L) htau hslack hden
  refine ⟨T,?_,hR⟩
  intro x
  have he : (2+2/(m:ℝ))*(1/L)=(2+2/(m:ℝ))/L := by ring
  have hh := (hT x).1
  rw [he] at hh
  exact ⟨le_min (hT x).2.1 hh,(hT x).2.2⟩

set_option pp.fullNames true
#print axioms spanning_packing_strength
#print axioms residual_component_density
#print axioms component_strength_feasible
#print axioms variable_quadratic_exceptional_prefix_error
#print axioms graph_component_quadratic_error
#print axioms connected_strength_quadratic_error
end Nightfall.AdaptiveSpectralRestoration
