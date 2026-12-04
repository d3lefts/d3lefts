import GESupportCoreHet
import Route1PolylogTools

/-! Proposition 3.2 (`prop:regroup`): regrouping.

Let a map `blk : κ → ι` partition the original coordinates into blocks of size at most `b`, and
let `C_W^B(μ)` be the multivariate Wyner information of `μ` viewed as a law on
`∏_B Ω^B`, where `Ω^B = {k // blk k = B} → β`. This is the Section 7 definition `wynerH`
on that heterogeneous product. Then bounded degree-`d` functions are simulated with the Route 1
constants of Theorem 3.1 at any `s > C_W^B(μ)`, using at most `b · n` original reads.

The proof follows the manuscript. Degree passes to block coordinates (`deg_block_regroup`). Each
block is tagged into one common alphabet by an injective coordinate map (`tagB`), and pushing
a block-product generator along this map keeps its cost (`wynerCI_pushMass_le`), so Theorem 3.1
applies. Each block query is answered by reading the block's original coordinates
(`compileBlocks`). -/
namespace Nightfall.GEv6.Regroup
open Finset Real Function
open Nightfall.Route1Polylog
open Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.Simulation
open Nightfall.GEv6.Het

/-! ### Pushforward along an injection keeps generator cost -/
section Push
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Pushforward of a mass function along `e`. -/
def pushMass (e : X → Y) (p : X → ℝ) (y : Y) : ℝ := ∑ x, if e x = y then p x else 0

theorem pushMass_apply_of_inj {e : X → Y} (he : Injective e) (p : X → ℝ) (x : X) :
    pushMass e p (e x) = p x := by
  unfold pushMass
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'
    rw [if_neg]
    exact fun h => hx' (he h)
  · simp

theorem pushMass_apply_of_not_mem (e : X → Y) (p : X → ℝ) {y : Y} (hy : ∀ x, e x ≠ y) :
    pushMass e p y = 0 := by
  unfold pushMass
  exact Finset.sum_eq_zero fun x _ => by rw [if_neg (hy x)]

theorem sum_pushMass_mul (e : X → Y) (p : X → ℝ) (g : Y → ℝ) :
    ∑ y, pushMass e p y * g y = ∑ x, p x * g (e x) := by
  unfold pushMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (e x)]
  · simp
  · intro y _ hy
    rw [if_neg (fun h => hy h.symm), zero_mul]
  · simp

theorem pushMass_total (e : X → Y) (p : X → ℝ) : ∑ y, pushMass e p y = ∑ x, p x := by
  have h := sum_pushMass_mul e p (fun _ => 1)
  simpa using h

theorem pushMass_nonneg (e : X → Y) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (y : Y) :
    0 ≤ pushMass e p y :=
  Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact hp x
    · exact le_rfl

theorem entropy_pushMass {e : X → Y} (he : Injective e) (p : X → ℝ) :
    entropy (pushMass e p) = entropy p := by
  unfold entropy
  have h : ∀ y, negMulLog (pushMass e p y) = ∑ x, if e x = y then negMulLog (p x) else 0 := by
    intro y
    by_cases hy : ∃ x, e x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [pushMass_apply_of_inj he, Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'
        rw [if_neg]
        exact fun h => hx' (he h)
      · simp
    · simp only [not_exists] at hy
      rw [pushMass_apply_of_not_mem e p hy, negMulLog_zero]
      exact (Finset.sum_eq_zero fun x _ => by rw [if_neg (hy x)]).symm
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

theorem pushMass_mixture {T : Type} [Fintype T] (e : X → Y) (w : T → ℝ) (Q : T → X → ℝ) :
    pushMass e (mixture w Q) = mixture w (fun t => pushMass e (Q t)) := by
  funext y
  unfold pushMass mixture
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem generatorInfo_pushMass {T : Type} [Fintype T] {e : X → Y} (he : Injective e)
    (w : T → ℝ) (Q : T → X → ℝ) :
    generatorInfo w (fun t => pushMass e (Q t)) = generatorInfo w Q := by
  unfold generatorInfo
  rw [← pushMass_mixture, entropy_pushMass he]
  simp only [entropy_pushMass he]

end Push

/-! ### Coordinatewise tagging into one common alphabet -/
section Tag
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
  [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
  {α : Type} [Fintype α] [DecidableEq α]

/-- Apply a map in each coordinate. -/
def tagMap (φ : ∀ j, A j → α) (x : Omega A) : ι → α := fun j => φ j (x j)

theorem tagMap_apply (φ : ∀ j, A j → α) (x : Omega A) (j : ι) : tagMap φ x j = φ j (x j) := rfl

theorem tagMap_injective {φ : ∀ j, A j → α} (hφ : ∀ j, Injective (φ j)) :
    Injective (tagMap φ) := by
  intro x x' h
  funext j
  exact hφ j (congrFun h j)

theorem pushMass_prodH (φ : ∀ j, A j → α) (P : ∀ j, A j → ℝ) :
    pushMass (tagMap φ) (prodH P) =
      prodH (A := fun _ : ι => α) (fun j => pushMass (φ j) (P j)) := by
  funext y
  unfold pushMass prodH tagMap
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (fun j => φ j (x j)) = y
  · rw [if_pos h]
    exact Finset.prod_congr rfl fun j _ => by rw [if_pos (congrFun h j)]
  · rw [if_neg h]
    have hex : ∃ j, φ j (x j) ≠ y j := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h (funext hc)
    obtain ⟨j, hj⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)).symm

/-- A product generator pushed coordinatewise into one common alphabet. -/
noncomputable def pushGen (φ : ∀ j, A j → α) {nu : Omega A → ℝ}
    (G : Generator (ProductAllowedH (A := A)) nu) :
    Generator (ProductAllowedH (A := fun _ : ι => α)) (pushMass (tagMap φ) nu) where
  n := G.n
  w := G.w
  Q := fun t => pushMass (tagMap φ) (G.Q t)
  w_nonneg := G.w_nonneg
  w_total := G.w_total
  Q_nonneg := fun t y => pushMass_nonneg _ (G.Q_nonneg t) y
  Q_total := fun t => (pushMass_total _ _).trans (G.Q_total t)
  Q_allowed := fun t => by
    obtain ⟨P, hP0, hP1, hQ⟩ := G.Q_allowed t
    refine ⟨fun j => pushMass (φ j) (P j), fun j a => pushMass_nonneg _ (hP0 j) a,
      fun j => (pushMass_total _ _).trans (hP1 j), ?_⟩
    rw [hQ, pushMass_prodH]
  output := by rw [← pushMass_mixture, G.output]

theorem pushGen_cost {φ : ∀ j, A j → α} (hφ : ∀ j, Injective (φ j)) {nu : Omega A → ℝ}
    (G : Generator (ProductAllowedH (A := A)) nu) : (pushGen φ G).cost = G.cost :=
  generatorInfo_pushMass (tagMap_injective hφ) G.w G.Q

/-- Tagging coordinatewise by injections cannot raise Wyner information: the Route 1
`wynerCI` of the tagged law is at most the Section 7 `C_W` of the original law. -/
theorem wynerCI_pushMass_le [Nonempty α] (φ : ∀ j, A j → α) (hφ : ∀ j, Injective (φ j))
    (nu : Omega A → ℝ) (hnu0 : ∀ x, 0 ≤ nu x) (hnu1 : ∑ x, nu x = 1) :
    wynerCI (pushMass (tagMap φ) nu) ≤ wynerH nu := by
  obtain ⟨G, hG⟩ := wynerH_generator_exists nu hnu0 hnu1
  have h0 : ∀ y, 0 ≤ pushMass (tagMap φ) nu y := pushMass_nonneg _ hnu0
  have h1 : ∑ y, pushMass (tagMap φ) nu y = 1 := (pushMass_total _ _).trans hnu1
  obtain ⟨H, hH⟩ := wynerH_generator_exists (A := fun _ : ι => α) _ h0 h1
  rw [← wynerH_const_eq_wynerCI, wynerH_minimum_cost _ H hH, wynerH_minimum_cost nu G hG,
    ← pushGen_cost hφ G]
  exact hH (pushGen φ G)

end Tag

/-! ### Blocks of original coordinates -/
section Blocks
variable {κ ι β : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] [Nonempty β] (blk : κ → ι)

/-- Block alphabet `Ω^B`: assignments to the original coordinates of block `B`. -/
abbrev BlockAlph (i : ι) : Type := {k // blk k = i} → β

/-- Reassemble an original configuration from its blocks. -/
def glueB (y : Omega (BlockAlph (β := β) blk)) : κ → β := fun k => y (blk k) ⟨k, rfl⟩

/-- Split an original configuration into its blocks. -/
def restrictB (x : κ → β) : Omega (BlockAlph (β := β) blk) := fun _ k => x k.1

/-- Original configurations and block configurations correspond. -/
def blockEquiv : (κ → β) ≃ Omega (BlockAlph (β := β) blk) where
  toFun := restrictB blk
  invFun := glueB blk
  left_inv := fun _ => rfl
  right_inv := fun y => by
    funext i k
    obtain ⟨k, rfl⟩ := k
    rfl

theorem blockEquiv_apply (x : κ → β) : blockEquiv blk x = restrictB blk x := rfl

/-- The law `μ` viewed on `∏_B Ω^B`. -/
def blockLaw (μ : (κ → β) → ℝ) : Omega (BlockAlph (β := β) blk) → ℝ :=
  fun y => μ (glueB blk y)

/-- Tag block `i` into the common alphabet `κ → β`, filling other coordinates by a default. -/
noncomputable def tagB (i : ι) (y : BlockAlph (β := β) blk i) : κ → β :=
  fun k => if h : blk k = i then y ⟨k, h⟩ else Classical.arbitrary β

theorem tagB_injective (i : ι) : Injective (tagB (β := β) blk i) := by
  intro y y' h
  funext k
  have hk := congrFun h k.1
  unfold tagB at hk
  rw [dif_pos k.2, dif_pos k.2] at hk
  exact hk

/-- Degree passes to block coordinates: a term meeting at most `d` coordinates meets at most
`d` blocks. -/
theorem deg_block_regroup {f : (κ → β) → ℝ} {d : ℕ} (hf : HasProdDegreeLE f d) :
    HasProdDegreeLE (fun z : ι → (κ → β) => f (fun k => z (blk k) k)) d := by
  classical
  obtain ⟨a, ha0, ha⟩ := hf
  have hexp : (fun z : ι → (κ → β) => f (fun k => z (blk k) k)) = fun z =>
      ∑ p : Finset κ × (κ → β), a p.1 p.2 * indMono p.1 p.2 (fun k => z (blk k) k) := by
    funext z
    rw [ha, Fintype.sum_prod_type]
  rw [hexp]
  apply deg_of_terms _ (fun p => p.1.image blk)
  · intro p
    by_cases h : p.1.card ≤ d
    · left
      exact Finset.card_image_le.trans h
    · right
      intro z
      rw [ha0 _ (by omega) _, zero_mul]
  · intro p z z' hzz'
    simp only
    congr 1
    unfold indMono
    exact Finset.prod_congr rfl fun k hk => by
      simp only [hzz' (blk k) (Finset.mem_image_of_mem blk hk)]

/-- Read the listed original coordinates one at a time, recording them in `acc`. -/
def readBlockList (L : List κ) (acc : κ → β) (cont : (κ → β) → DTree κ β) : DTree κ β :=
  match L with
  | [] => cont acc
  | k :: L => DTree.node k (fun c => readBlockList L (Function.update acc k c) cont)

theorem fill_cons (L : List κ) (k : κ) (acc x : κ → β) :
    (fun k' => if k' ∈ L then x k' else Function.update acc k (x k) k') =
      (fun k' => if k' ∈ k :: L then x k' else acc k') := by
  funext k'
  by_cases h1 : k' ∈ L
  · simp [h1]
  · by_cases h2 : k' = k
    · subst h2
      simp
    · simp [h1, h2]

theorem readBlockList_eval (L : List κ) (acc : κ → β) (cont : (κ → β) → DTree κ β)
    (x : κ → β) :
    (readBlockList L acc cont).eval x =
      (cont (fun k => if k ∈ L then x k else acc k)).eval x := by
  induction L generalizing acc with
  | nil => simp [readBlockList]
  | cons k L ih =>
    simp only [readBlockList, DTree.eval]
    rw [ih, fill_cons]

theorem readBlockList_queries (L : List κ) (acc : κ → β) (cont : (κ → β) → DTree κ β)
    (x : κ → β) :
    (readBlockList L acc cont).queries x =
      L.length + (cont (fun k => if k ∈ L then x k else acc k)).queries x := by
  induction L generalizing acc with
  | nil => simp [readBlockList]
  | cons k L ih =>
    simp only [readBlockList, DTree.queries]
    rw [ih, fill_cons, List.length_cons]
    omega

/-- The original coordinates of block `i`, listed once. -/
noncomputable def blockList (i : ι) : List κ := (univ.filter (fun k => blk k = i)).toList

theorem fill_block (x : κ → β) (j : ι) :
    (fun k => if k ∈ blockList blk j then x k else Classical.arbitrary β) =
      tagB blk j (restrictB blk x j) := by
  funext k
  unfold tagB restrictB blockList
  by_cases h : blk k = j
  · rw [dif_pos h, if_pos (by simp [h])]
  · rw [dif_neg h, if_neg (by simp [h])]

/-- Compile a tree over block coordinates into a tree over original coordinates: each block query
reads the block's original coordinates. -/
noncomputable def compileBlocks : DTree ι (κ → β) → DTree κ β
  | .leaf v bad => .leaf v bad
  | .node j t => readBlockList (blockList blk j) (fun _ => Classical.arbitrary β)
      (fun v => compileBlocks (t v))

theorem compileBlocks_eval (T : DTree ι (κ → β)) (x : κ → β) :
    (compileBlocks blk T).eval x = T.eval (tagMap (tagB blk) (restrictB blk x)) := by
  induction T with
  | leaf v bad => rfl
  | node j t ih =>
    simp only [compileBlocks, DTree.eval, readBlockList_eval, fill_block, tagMap_apply]
    exact ih _

theorem compileBlocks_queries (b : ℕ) (hb : ∀ i, (univ.filter (fun k => blk k = i)).card ≤ b)
    (T : DTree ι (κ → β)) (x : κ → β) :
    (compileBlocks blk T).queries x ≤ b * T.queries (tagMap (tagB blk) (restrictB blk x)) := by
  induction T with
  | leaf v bad => simp [compileBlocks, DTree.queries]
  | node j t ih =>
    simp only [compileBlocks, DTree.queries, readBlockList_queries, fill_block, tagMap_apply]
    have hL : (blockList blk j).length ≤ b := by
      unfold blockList
      rw [Finset.length_toList]
      exact hb j
    have hq := ih (tagB blk j (restrictB blk x j))
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- **Proposition 3.2 (regrouping).** Let `blk` partition the original coordinates into blocks of
size at most `b`, and let `C_W^B(μ) = wynerH (blockLaw blk μ)` be the multivariate Wyner
information of `μ` viewed as a law on `∏_B Ω^B`. For every bounded `f` of product degree at
most `d` in the original coordinates and every `s > C_W^B(μ)`, there is a decision tree making
at most `b · n` original reads with the Route 1 error bound of Theorem 3.1. -/
theorem regrouping (μ : (κ → β) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (b : ℕ) (hb : ∀ i, (univ.filter (fun k => blk k = i)).card ≤ b)
    (f : (κ → β) → ℝ) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : HasProdDegreeLE f d) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (ε : ℝ) (hε : 0 < ε)
    (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : wynerH (blockLaw blk μ) < s) :
    ∃ t : DTree κ β, (∀ x, t.queries x ≤ b * n) ∧
      ∑ x, μ x * (if ε < |f x - t.eval x| then (1 : ℝ) else 0) ≤
        ((Real.pi ^ 2 * (d : ℝ) ^ 2 / 2) / (2 * gam d τ) +
          s / (etaC d τ ^ 2 * w0C (Real.pi ^ 2 * (d : ℝ) ^ 2 / 2) d τ)) / n + τ / ε ^ 2 := by
  have hB0 : ∀ y, 0 ≤ blockLaw blk μ y := fun y => hμ0 _
  have hB1 : ∑ y, blockLaw blk μ y = 1 :=
    (Equiv.sum_comp (blockEquiv blk).symm μ).trans hμ1
  have hν0 : ∀ z, 0 ≤ pushMass (tagMap (tagB blk)) (blockLaw blk μ) z := pushMass_nonneg _ hB0
  have hν1 : ∑ z, pushMass (tagMap (tagB blk)) (blockLaw blk μ) z = 1 :=
    (pushMass_total _ _).trans hB1
  have hW : wynerGen (pushMass (tagMap (tagB blk)) (blockLaw blk μ)) < s := by
    rw [← wynerCI_eq_wynerGen]
    exact lt_of_le_of_lt (wynerCI_pushMass_le (tagB blk) (tagB_injective blk) _ hB0 hB1) hs
  set F : (ι → (κ → β)) → ℝ := fun z => f (fun k => z (blk k) k) with hFdef
  obtain ⟨T, hTq, hTerr⟩ := route1_wyner_general _ hν0 hν1 F (fun z => hf01 _) d hd
    (deg_block_regroup blk hdeg) τ hτ hτ1 ε hε n hn s hW
  refine ⟨compileBlocks blk T, fun x =>
    (compileBlocks_queries blk b hb T x).trans (Nat.mul_le_mul_left b (hTq _)), ?_⟩
  have hF : ∀ x, F (tagMap (tagB blk) (restrictB blk x)) = f x := by
    intro x
    simp [hFdef, tagMap, tagB, restrictB]
  have hsum : ∑ x, μ x * (if ε < |f x - (compileBlocks blk T).eval x| then (1 : ℝ) else 0) =
      ∑ z, pushMass (tagMap (tagB blk)) (blockLaw blk μ) z *
        (if ε < |F z - T.eval z| then (1 : ℝ) else 0) := by
    rw [sum_pushMass_mul]
    refine Fintype.sum_equiv (blockEquiv blk) _ _ (fun x => ?_)
    simp only [blockEquiv_apply, compileBlocks_eval, hF]
    rfl
  rw [hsum]
  exact hTerr

end Blocks

end Nightfall.GEv6.Regroup
