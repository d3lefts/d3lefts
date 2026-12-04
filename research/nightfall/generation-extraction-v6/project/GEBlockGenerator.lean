import GEBlockEdgeLaw
import GEWyner
import GEInfoTree

/-! Proposition 8.2: actual finite generators, allowing the partition
to change with the latent. This uses the existing entropy and component
optimization machinery, not a substitute objective. -/
namespace Nightfall.GEv6.BlockProductSupport
open Finset Nightfall.GEv6 Nightfall.GEv6.SupportCommon

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- Labels in Option ι allow a representative for each nonempty block.
Unused labels do not affect the probability law. -/
def BlockAllowed (k : ℕ) (p : (∀ i, A i) → ℝ) : Prop :=
  ∃ (blk : ι → Option ι) (q : Option ι → (∀ i, A i) → ℝ),
    (∀ b, (univ.filter (fun i => blk i = b)).card ≤ k) ∧
    (∀ b z, 0 ≤ q b z) ∧
    (∀ b z z', (∀ i, blk i = b → z i = z' i) → q b z = q b z') ∧
    (∀ z, p z = ∏ b, q b z) ∧ ∑ z, p z = 1

theorem blockAllowed_prob (k : ℕ) (p : (∀ i, A i) → ℝ)
    (h : BlockAllowed k p) : (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1 := by
  obtain ⟨blk,q,hs,hq,hloc,he,ht⟩ := h
  refine ⟨?_,ht⟩
  intro z
  rw [he]
  exact Finset.prod_nonneg (fun b _ => hq b z)

theorem blockAllowed_reach (k : ℕ) (p : (∀ i, A i) → ℝ)
    (h : BlockAllowed k p) (Ω : Set (∀ i, A i))
    (hsupp : ∀ z, 0 < p z → z ∈ Ω)
    {x y : ∀ i, A i} (hx : 0 < p x) (hy : 0 < p y) :
    Relation.ReflTransGen (Edge Ω k) x y := by
  obtain ⟨blk,q,hs,hq,hloc,he,ht⟩ := h
  apply blockProduct_reach Ω k blk hs q hq hloc
  · intro z hz
    exact hsupp z (by rwa [he])
  · rwa [← he]
  · rwa [← he]

open Classical in
noncomputable def pointLaw (x : ∀ i, A i) (z : ∀ i, A i) : ℝ :=
  if z = x then 1 else 0

theorem pointLaw_allowed (k : ℕ) (hk : 1 ≤ k) (x : ∀ i, A i) :
    BlockAllowed k (pointLaw x) := by
  classical
  let blk : ι → Option ι := some
  let q : Option ι → (∀ i, A i) → ℝ := fun b z =>
    match b with
    | none => 1
    | some i => if z i = x i then 1 else 0
  refine ⟨blk,q,?_,?_,?_,?_,?_⟩
  · intro b
    cases b with
    | none => simp [blk]
    | some i =>
      have he : (univ.filter (fun j => blk j = some i)) = {i} := by
        ext j
        simp [blk]
      rw [he,Finset.card_singleton]
      exact hk
  · intro b z
    cases b with
    | none => simp [q]
    | some i =>
      dsimp [q]
      split <;> norm_num
  · intro b z z' h
    cases b with
    | none => rfl
    | some i =>
      have he := h i rfl
      simp [q,he]
  · intro z
    by_cases hz : z = x
    · subst z
      rw [pointLaw,if_pos rfl]
      symm
      apply Finset.prod_eq_one
      intro b _
      cases b <;> simp [q]
    · rw [pointLaw,if_neg hz]
      symm
      have hn : ∃ i, z i ≠ x i := by
        by_contra! h
        exact hz (funext h)
      obtain ⟨i,hi⟩ := hn
      exact Finset.prod_eq_zero (mem_univ (some i)) (by simp [q,hi])
  · simp [pointLaw]

/-- Every normalized law has a finite admissible generator using only
point masses; no compactness or positive-support assumption is needed. -/
theorem block_generator_exists (k : ℕ) (hk : 1 ≤ k) (p : (∀ i, A i) → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) :
    Nonempty (Generator (BlockAllowed k) p) := by
  classical
  have hQ (x : ∀ i, A i) := pointLaw_allowed k hk x
  have hmix : mixture p pointLaw = p := by
    funext z
    unfold mixture
    rw [Finset.sum_eq_single z]
    · simp [pointLaw]
    · intro x _ hx
      simp [pointLaw,Ne.symm hx]
    · simp
  obtain ⟨G,_⟩ := finite_generator_of_mixture (BlockAllowed k) p p pointLaw hp hp1
    (fun x => (blockAllowed_prob k _ (hQ x)).1)
    (fun x => (blockAllowed_prob k _ (hQ x)).2) hQ hmix
  exact ⟨G⟩

/-- Every positive latent row is confined to an actual source component.
The component label is therefore determined by that latent, even when
the latent is allowed to select its own partition. -/
theorem block_generator_common {K : Type} (k : ℕ)
    (nu : (∀ i, A i) → ℝ) (c : (∀ i, A i) → K)
    (hc : ∀ x y, Relation.ReflTransGen (Edge {z | 0 < nu z} k) x y → c x = c y)
    (G : Generator (BlockAllowed k) nu) :
    ∃ ct : Fin G.n → K, ∀ t x, G.w t * G.Q t x ≠ 0 → c x = ct t := by
  classical
  have hpos : ∀ t, ∃ x, 0 < G.Q t x := by
    intro t
    by_contra! h
    have hz : (∑ x, G.Q t x) ≤ 0 := Finset.sum_nonpos fun x _ => h x
    rw [G.Q_total] at hz
    norm_num at hz
  choose x₀ hx₀ using hpos
  refine ⟨fun t => c (x₀ t),?_⟩
  intro t x htx
  have hw : 0 < G.w t := by
    by_contra! h
    have he := le_antisymm h (G.w_nonneg t)
    simp [he] at htx
  have hQx : 0 < G.Q t x := by
    by_contra! h
    have he := le_antisymm h (G.Q_nonneg t x)
    simp [he] at htx
  have hn (z : ∀ i, A i) (hz : 0 < G.Q t z) : 0 < nu z := by
    have hle : G.w t * G.Q t z ≤ ∑ s, G.w s * G.Q s z :=
      Finset.single_le_sum (fun s _ => mul_nonneg (G.w_nonneg s) (G.Q_nonneg s z))
        (mem_univ t)
    have he := congrFun G.output z
    unfold mixture at he
    rw [← he]
    exact (mul_pos hw hz).trans_le hle
  exact hc x (x₀ t) (blockAllowed_reach k (G.Q t) (G.Q_allowed t)
    {z | 0 < nu z} hn hQx (hx₀ t))

noncomputable def blockCost (k : ℕ) (nu : (∀ i, A i) → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ G : Generator (BlockAllowed k) nu, G.cost = v}

/-- Exact component decomposition in nats. The compactness obligation
is exposed as a separate gate for the allowed-law family. -/
theorem block_cost_split_of_compact {K : Type} [Fintype K] [DecidableEq K]
    (k : ℕ) (hk : 1 ≤ k) (hcompact : IsCompact {p : (∀ i, A i) → ℝ | BlockAllowed k p})
    (nu : (∀ i, A i) → ℝ) (hnu : ∀ z, 0 ≤ nu z) (hnu1 : ∑ z, nu z = 1)
    (c : (∀ i, A i) → K)
    (hc : ∀ x y, Relation.ReflTransGen (Edge {z | 0 < nu z} k) x y → c x = c y)
    (hcell : ∀ j, 0 < sliceMass c nu j) :
    blockCost k nu = entropy (sliceMass c nu) +
      ∑ j, sliceMass c nu j * blockCost k (conditionalMass c nu j) := by
  classical
  have hex (j : K) : ∃ G : Generator (BlockAllowed k) (conditionalMass c nu j),
      ∀ H : Generator (BlockAllowed k) (conditionalMass c nu j), G.cost ≤ H.cost := by
    obtain ⟨G₀⟩ := block_generator_exists k hk _ (conditional_nonneg c nu hnu j)
      (conditional_total c nu j (hcell j).ne')
    exact compact_generator_minimum _ hcompact
      (fun p hp => blockAllowed_prob k p hp) _ G₀
  choose G hG using hex
  have h := optimized_component_minimum (BlockAllowed k) nu c hnu hnu1 hcell
    (block_generator_common k nu c hc) G hG
  have he (j : K) : blockCost k (conditionalMass c nu j) = (G j).cost := by
    unfold blockCost
    have hl : IsLeast {v : ℝ | ∃ H : Generator (BlockAllowed k) (conditionalMass c nu j),
        H.cost = v} (G j).cost := by
      refine ⟨⟨G j,rfl⟩,?_⟩
      rintro v ⟨H,rfl⟩
      exact hG j H
    exact hl.csInf_eq
  unfold blockCost
  rw [h.csInf_eq]
  change entropy (sliceMass c nu) + ∑ j, sliceMass c nu j * (G j).cost =
    entropy (sliceMass c nu) + ∑ j, sliceMass c nu j * blockCost k (conditionalMass c nu j)
  simp only [he]


/-- The infimum splits without needing compactness or attainment.
Approximate each conditional infimum, then assemble the finite latents. -/
theorem block_cost_split {K : Type} [Fintype K] [DecidableEq K]
    (k : ℕ) (hk : 1 ≤ k)
    (nu : (∀ i, A i) → ℝ) (hnu : ∀ z, 0 ≤ nu z) (hnu1 : ∑ z, nu z = 1)
    (c : (∀ i, A i) → K)
    (hc : ∀ x y, Relation.ReflTransGen (Edge {z | 0 < nu z} k) x y → c x = c y)
    (hcell : ∀ j, 0 < sliceMass c nu j) :
    blockCost k nu = entropy (sliceMass c nu) +
      ∑ j, sliceMass c nu j * blockCost k (conditionalMass c nu j) := by
  classical
  let V (p : (∀ i, A i) → ℝ) : Set ℝ :=
    {v | ∃ G : Generator (BlockAllowed k) p, G.cost = v}
  have hbelow (p : (∀ i, A i) → ℝ) : BddBelow (V p) := by
    refine ⟨0,?_⟩
    rintro v ⟨G,rfl⟩
    exact generatorInfo_nonnegative G.w G.Q G.w_nonneg G.w_total G.Q_nonneg
  have hne (p : (∀ i, A i) → ℝ) (hp : ∀ z, 0 ≤ p z)
      (hp1 : ∑ z, p z = 1) : (V p).Nonempty := by
    obtain ⟨G⟩ := block_generator_exists k hk p hp hp1
    exact ⟨G.cost,G,rfl⟩
  have hcond0 (j : K) : ∀ z, 0 ≤ conditionalMass c nu j z :=
    conditional_nonneg c nu hnu j
  have hcond1 (j : K) : ∑ z, conditionalMass c nu j z = 1 :=
    conditional_total c nu j (hcell j).ne'
  have hle (p : (∀ i, A i) → ℝ) (G : Generator (BlockAllowed k) p) :
      blockCost k p ≤ G.cost := csInf_le (hbelow p) ⟨G,rfl⟩
  have htotal : ∑ j, sliceMass c nu j = 1 :=
    (slice_mass_total c nu).trans hnu1
  apply le_antisymm
  · by_contra! h
    let rhs := entropy (sliceMass c nu) +
      ∑ j, sliceMass c nu j * blockCost k (conditionalMass c nu j)
    let eps := (blockCost k nu - rhs)/2
    have heps : 0 < eps := by
      dsimp [eps,rhs]
      linarith
    have hex (j : K) : ∃ G : Generator (BlockAllowed k) (conditionalMass c nu j),
        G.cost < blockCost k (conditionalMass c nu j) + eps := by
      have ht : sInf (V (conditionalMass c nu j)) <
          blockCost k (conditionalMass c nu j) + eps := by
        change blockCost k (conditionalMass c nu j) < _
        linarith
      obtain ⟨v,hv,hlt⟩ := exists_lt_of_csInf_lt
        (hne _ (hcond0 j) (hcond1 j)) ht
      obtain ⟨G,rfl⟩ := hv
      exact ⟨G,hlt⟩
    choose G hG using hex
    obtain ⟨H,hH⟩ := assemble_generators (BlockAllowed k) nu c hnu hnu1 G
    have hs : (∑ j, sliceMass c nu j * (G j).cost) ≤
        ∑ j, sliceMass c nu j * (blockCost k (conditionalMass c nu j) + eps) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hG j).le (hcell j).le
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,htotal,one_mul] at hs
    have hh := hle nu H
    rw [hH] at hh
    dsimp [eps,rhs] at hs
    linarith
  · change _ ≤ sInf (V nu)
    apply le_csInf (hne nu hnu hnu1)
    rintro v ⟨G,rfl⟩
    obtain ⟨ct,hs⟩ := block_generator_common k nu c hc G
    rw [generator_cost_split (BlockAllowed k) nu c G ct hs hcell]
    have hh : (∑ j, sliceMass c nu j * blockCost k (conditionalMass c nu j)) ≤
        ∑ j, sliceMass c nu j *
          (restrictGenerator (BlockAllowed k) nu c G ct hs j (hcell j)).cost :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (hle _ (restrictGenerator (BlockAllowed k) nu c G ct hs j (hcell j))) (hcell j).le
    linarith

end Nightfall.GEv6.BlockProductSupport
