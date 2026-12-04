import GEBlockGenerator

/-! Maximality is relative to *all generators of the fixed source*.
It is not enough to exhibit an isolated product law on an edge:
we must embed that law as a positive latent row of the same source. -/
namespace Nightfall.GEv6.BlockProductSupport
open Finset Nightfall.GEv6 Nightfall.GEv6.SupportCommon

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

open Classical in
noncomputable def edgeLaw (x y : ∀ i, A i) (z : ∀ i, A i) : ℝ :=
  if z = x ∨ z = y then 1/2 else 0

theorem edgeLaw_allowed (k : ℕ) (hk : 1 ≤ k)
    (Ω : Set (∀ i, A i)) {x y : ∀ i, A i}
    (h : Edge Ω k x y) (hne : x ≠ y) :
    BlockAllowed k (edgeLaw x y) := by
  classical
  let S := univ.filter (fun i => x i ≠ y i)
  obtain ⟨hS,hagree⟩ := agree_of_edge h
  have he (z : ∀ i, A i) : edgeLaw x y z = ∏ b : Option ι, edgeFactor S x y b z :=
    (edgeFactor_product S x y z hagree).symm
  refine ⟨edgeBlock S,edgeFactor S x y,edgeBlock_size S k hS hk,
    edgeFactor_nonneg S x y,edgeFactor_local S x y,he,?_⟩
  simp_rw [he]
  exact edgeFactor_total S x y hne hagree

/-- A local edge of the positive support occurs in one positive latent
row of a generator of the original law, with all remaining rows Dirac. -/
theorem block_generator_contains_edge (k : ℕ) (hk : 1 ≤ k)
    (nu : (∀ i, A i) → ℝ) (hnu : ∀ z, 0 ≤ nu z) (hnu1 : ∑ z, nu z = 1)
    {x y : ∀ i, A i} (hedge : Edge {z | 0 < nu z} k x y) (hne : x ≠ y) :
    ∃ G : Generator (BlockAllowed k) nu, ∃ t : Fin G.n,
      G.w t * G.Q t x ≠ 0 ∧ G.w t * G.Q t y ≠ 0 := by
  classical
  let X := (∀ i, A i)
  let L := edgeLaw x y
  have hL : BlockAllowed k L := edgeLaw_allowed k hk _ hedge hne
  have hprob := blockAllowed_prob k L hL
  let lam := min (nu x) (nu y)
  have hlam : 0 < lam := lt_min hedge.1 hedge.2.1
  let rem : X → ℝ := fun z => nu z - lam * L z
  have hrem (z : X) : 0 ≤ rem z := by
    by_cases hz : z = x ∨ z = y
    · have hle : lam ≤ nu z := by
        rcases hz with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
      change 0 ≤ nu z - lam * edgeLaw x y z
      rw [edgeLaw,if_pos hz]
      linarith
    · change 0 ≤ nu z - lam * edgeLaw x y z
      simpa [edgeLaw,hz] using hnu z
  have hrem1 : ∑ z, rem z = 1 - lam := by
    simp only [rem,Finset.sum_sub_distrib,← Finset.mul_sum]
    change (∑ z : (∀ i,A i), nu z) - lam * (∑ z : (∀ i,A i), L z) = 1-lam
    rw [hnu1,hprob.2,mul_one]
  let w : Option X → ℝ := fun t => match t with
    | none => lam
    | some z => rem z
  let Q : Option X → X → ℝ := fun t => match t with
    | none => L
    | some z => pointLaw z
  have hw0 (t : Option X) : 0 ≤ w t := by
    cases t with
    | none => exact hlam.le
    | some z => exact hrem z
  have hw1 : ∑ t, w t = 1 := by
    rw [Fintype.sum_option]
    change lam + (∑ z, rem z) = 1
    rw [hrem1]
    ring
  have hQ (t : Option X) : BlockAllowed k (Q t) := by
    cases t with
    | none => exact hL
    | some z => exact pointLaw_allowed k hk z
  have hout : mixture w Q = nu := by
    funext z
    unfold mixture
    rw [Fintype.sum_option]
    change lam * L z + (∑ u, rem u * pointLaw u z) = nu z
    have hs : (∑ u, rem u * pointLaw u z) = rem z := by
      rw [Finset.sum_eq_single z]
      · simp [pointLaw]
      · intro u _ hu
        simp [pointLaw,Ne.symm hu]
      · simp
    rw [hs]
    dsimp [rem]
    ring
  let e := Fintype.equivFin (Option X)
  let G : Generator (BlockAllowed k) nu :=
    { n := Fintype.card (Option X)
      w := fun i => w (e.symm i)
      Q := fun i => Q (e.symm i)
      w_nonneg := fun i => hw0 (e.symm i)
      w_total := (Equiv.sum_comp e.symm w).trans hw1
      Q_nonneg := fun i z => (blockAllowed_prob k _ (hQ (e.symm i))).1 z
      Q_total := fun i => (blockAllowed_prob k _ (hQ (e.symm i))).2
      Q_allowed := fun i => hQ (e.symm i)
      output := by
        funext z
        unfold mixture
        exact (Equiv.sum_comp e.symm (fun t => w t * Q t z)).trans (congrFun hout z) }
  refine ⟨G,e none,?_⟩
  have he : e.symm (e (none : Option X)) = none := e.symm_apply_apply none
  have hx : 0 < edgeLaw x y x := by
    rw [edgeLaw,if_pos (Or.inl rfl)]
    norm_num
  have hy : 0 < edgeLaw x y y := by
    rw [edgeLaw,if_pos (Or.inr rfl)]
    norm_num
  change w (e.symm (e none)) * Q (e.symm (e none)) x ≠ 0 ∧
    w (e.symm (e none)) * Q (e.symm (e none)) y ≠ 0
  rw [he]
  exact ⟨(mul_pos hlam hx).ne',(mul_pos hlam hy).ne'⟩

/-- The universal deterministic common statistics of variable-partition
generators of the fixed law are exactly the complement-common functions,
hence exactly its support-component invariants. -/
theorem all_block_generators_common_iff {K : Type}
    (k : ℕ) (hk : 1 ≤ k) (nu : (∀ i, A i) → ℝ)
    (hnu : ∀ z, 0 ≤ nu z) (hnu1 : ∑ z, nu z = 1)
    (F : (∀ i, A i) → K) :
    (∀ G : Generator (BlockAllowed k) nu, ∃ ct : Fin G.n → K,
      ∀ t z, G.w t * G.Q t z ≠ 0 → F z = ct t) ↔
      CommonToViews {z | 0 < nu z} k F := by
  constructor
  · intro h
    apply (common_iff_component_invariant F).2
    intro x hx y hxy
    induction hxy with
    | refl => rfl
    | @tail b c _ hbc ih =>
      apply ih.trans
      by_cases hne : b = c
      · rw [hne]
      · obtain ⟨G,t,hb,hc⟩ := block_generator_contains_edge k hk nu hnu hnu1 hbc hne
        obtain ⟨ct,hct⟩ := h G
        exact (hct t b hb).trans (hct t c hc).symm
  · intro h
    apply block_generator_common k nu F
    intro x y hxy
    induction hxy with
    | refl => rfl
    | @tail b c _ hbc ih =>
      obtain ⟨hs,hagree⟩ := agree_of_edge hbc
      exact ih.trans (h _ hs b hbc.1 c hbc.2.1 hagree)

end Nightfall.GEv6.BlockProductSupport
