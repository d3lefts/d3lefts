import NormBound
import SourceGeometry
import ActualFiber

/-!
# Theorem 1 for binary pure-tensor rows: localization covers (Lemma 4, §3, Eq. (8))

Rows are the pure tensors `prefixTensor f L i` (functions on `Coord K L`, i.e. on
`K^L`) with nonzero factors `f i 0, …, f i (L-1)`. Connected restrictions of size
`u` vary in at most `u - 2` sites and therefore lie in one block of the partition
by outside factors; each block has at most `Q^{u-2}` rows, `Q = 2^{|K|} - 1`.
-/

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval sign)
open Nightfall.TensorCharacterV12.Wave4 (prefixTensor Coord Varying Connected Splits)
open Nightfall.TensorCharacterV21 (canonicalCoeffs F2)
set_option maxHeartbeats 20000000
noncomputable section
attribute [local instance 10] Classical.propDecidable

variable {I K : Type*} [Fintype I] [LinearOrder I] [Fintype K] [DecidableEq K]

/-- A support is connected when no nonempty proper part splits it rank-additively
(equivalently, with trivially intersecting spans). -/
def ConnR {P : Type*} (g : I → P → F2) (U : Finset I) : Prop :=
  ∀ A ⊆ U, A.Nonempty → A ≠ U →
    ¬ Disjoint (Nightfall.TensorCharacterV21.rowSpan g A)
      (Nightfall.TensorCharacterV21.rowSpan g (U \ A))

/-- Connected supports of size at least three. -/
def activeSets {P : Type*} (g : I → P → F2) : Finset (Finset I) :=
  univ.filter (fun U => 3 ≤ U.card ∧ ConnR g U)

/-- Lemma 7 (support part): the logarithm vanishes off connected supports of
size at least three. -/
theorem ellC_vanish {P : Type*} (g : I → P → F2) (hn : ∀ i, g i ≠ 0)
    (hi : Function.Injective g) (U : Finset I) (hU : U ∉ activeSets g) (x : I → Bool) :
    ellC g U x = 0 := by
  simp only [activeSets, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hU
  rcases hU with hU | hU
  · exact Nightfall.TensorCharacterV21.symbol_log_small_zero g (signs x) hn hi U (by omega)
  · simp only [ConnR, not_forall, not_not] at hU
    obtain ⟨A, hAU, hA, hne, hd⟩ := hU
    have hB : (U \ A).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      apply hne
      apply Finset.Subset.antisymm hAU
      intro a ha
      by_contra haA
      have : a ∈ U \ A := Finset.mem_sdiff.mpr ⟨ha, haA⟩
      rw [he] at this
      simp at this
    have hz := Nightfall.TensorCharacterV21.symbol_log_disconnected_zero g (signs x) A (U \ A)
      hA hB Finset.disjoint_sdiff hd
    rw [Finset.union_sdiff_of_subset hAU] at hz
    exact hz

/-- Varying sites of a support (sites `< L` where the factors are not constant). -/
def vset (f : I → ℕ → K → F2) (L : ℕ) (U : Finset I) : Finset ℕ :=
  (range L).filter (fun j => ∃ a ∈ U, ∃ b ∈ U, f a j ≠ f b j)

theorem rowSpan_map {P : Type*} (g : I → P → F2) (U : Finset I) (g' : ↥U → P → F2)
    (hg : ∀ i, g' i = g i.val) (A : Finset ↥U) :
    Nightfall.TensorCharacterV12.Wave4.rowSpan g' A =
      Nightfall.TensorCharacterV21.rowSpan g (A.map (Function.Embedding.subtype _)) := by
  unfold Nightfall.TensorCharacterV12.Wave4.rowSpan Nightfall.TensorCharacterV21.rowSpan
  congr 1
  ext v
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.val, ⟨i, hi, rfl⟩, (hg i).symm⟩
  · rintro ⟨a, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, hg i⟩

theorem map_compl_eq (U : Finset I) (A : Finset ↥U) :
    (Aᶜ).map (Function.Embedding.subtype _) = U \ A.map (Function.Embedding.subtype _) := by
  ext a
  simp only [Finset.mem_map, Finset.mem_compl, Function.Embedding.coe_subtype,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i.prop, ?_⟩
    rintro ⟨j, hj, hji⟩
    exact hi (Subtype.ext hji ▸ hj)
  · rintro ⟨ha, hn⟩
    exact ⟨⟨a, ha⟩, fun h => hn ⟨⟨a, ha⟩, h, rfl⟩, rfl⟩

/-- Lemma 4: a connected support varies in at most `|U| - 2` sites. -/
theorem connected_vset (f : I → ℕ → K → F2) (L : ℕ) (hb : ∀ i j, f i j ≠ 0)
    (U : Finset I) (hU : 2 ≤ U.card) (hc : ConnR (prefixTensor f L) U) :
    (vset f L U).card + 2 ≤ U.card := by
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  haveI : Nonempty ↥U := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let f' : ↥U → ℕ → K → F2 := fun i => f i.val
  have hb' : ∀ i j, f' i j ≠ 0 := fun i j => hb i.val j
  have hcard : Fintype.card ↥U = U.card := Fintype.card_coe U
  have hrow : ∀ i : ↥U, prefixTensor f' L i = prefixTensor f L i.val :=
    fun i => Nightfall.TensorCharacterV21.prefix_restrict f Subtype.val L i
  have hconn : Connected (prefixTensor f' L) := by
    intro A' hA' hneA hs
    rw [Nightfall.TensorCharacterV12.Wave4.relation_split_iff_disjoint] at hs
    rw [rowSpan_map (prefixTensor f L) U _ hrow, rowSpan_map (prefixTensor f L) U _ hrow,
      map_compl_eq] at hs
    apply hc (A'.map (Function.Embedding.subtype _))
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      exact i.prop
    · exact hA'.map
    · intro heq
      apply hneA
      apply Finset.eq_univ_of_forall
      intro i
      have : i.val ∈ A'.map (Function.Embedding.subtype _) := by
        rw [heq]
        exact i.prop
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp this
      exact (Subtype.ext hji) ▸ hj
    · exact hs
  have hloc := Nightfall.TensorCharacterV12.SourceGeometry.rank_connected_locality f' L hb'
    (by omega) ((Nightfall.TensorCharacterV12.Wave4.connected_iff_rank_connected _).mp hconn)
  have hv : (range L).filter (Varying f') = vset f L U := by
    unfold vset
    apply Finset.filter_congr
    intro j _
    simp only [Varying, f']
    constructor
    · rintro ⟨a, b, hab⟩
      exact ⟨a.val, a.prop, b.val, b.prop, hab⟩
    · rintro ⟨a, ha, b, hb, hab⟩
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩
  rw [hv, hcard] at hloc
  exact hloc.2

/-- Partition of rows by their factors outside the site set `J`. -/
def blk (f : I → ℕ → K → F2) (L : ℕ) (J : Finset ℕ) (i : I) : Fin L → K → F2 :=
  fun n => if n.val ∈ J then 0 else f i n.val

/-- The block label of a support (any of its rows, outside its varying sites). -/
def tagOf (f : I → ℕ → K → F2) (L : ℕ) (U : Finset I) : Fin L → K → F2 :=
  if h : U.Nonempty then blk f L (vset f L U) (U.min' h) else 0

/-- Admissible varying-site sets for supports of size `u`. -/
def coverSets (L u : ℕ) : Finset (Finset ℕ) :=
  (range L).powerset.filter (fun J => J.card ≤ u - 2)

theorem blk_tag (f : I → ℕ → K → F2) (L : ℕ) (U : Finset I) (hU : U.Nonempty)
    (i : I) (hi : i ∈ U) : blk f L (vset f L U) i = tagOf f L U := by
  rw [tagOf, dif_pos hU]
  funext n
  unfold blk
  split_ifs with hn
  · rfl
  · by_contra hne
    apply hn
    unfold vset
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr n.isLt,
      ⟨i, hi, U.min' hU, Finset.min'_mem U hU, hne⟩⟩

theorem card_nonzero_vectors :
    Fintype.card {v : K → F2 // v ≠ 0} = 2 ^ Fintype.card K - 1 := by
  show Fintype.card {v : K → F2 // ¬ v = 0} = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, ZMod.card]

theorem blk_card (f : I → ℕ → K → F2) (L : ℕ) (hb : ∀ i j, f i j ≠ 0)
    (hinj : Function.Injective (prefixTensor f L)) (J : Finset ℕ) (b : Fin L → K → F2) :
    ((univ : Finset I).filter (fun i => blk f L J i = b)).card ≤
      (2 ^ Fintype.card K - 1) ^ J.card := by
  let φ : I → (↥J → {v : K → F2 // v ≠ 0}) := fun i j => ⟨f i j.val, hb i j.val⟩
  have h := Finset.card_le_card_of_injOn (s := (univ : Finset I).filter (fun i => blk f L J i = b))
    (t := (univ : Finset (↥J → {v : K → F2 // v ≠ 0}))) φ
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
      intro i hi i' hi' he
      have hbi := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have hbi' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi')).2
      apply hinj
      apply (Nightfall.TensorCharacterV12.SourceGeometry.prefix_tensor_unique f hb i i' L).mpr
      intro k hk
      by_cases hkJ : k ∈ J
      · have := congrFun he ⟨k, hkJ⟩
        exact congrArg Subtype.val this
      · have h1 := congrFun hbi ⟨k, hk⟩
        have h2 := congrFun hbi' ⟨k, hk⟩
        simp [blk, hkJ] at h1 h2
        exact h1.trans h2.symm)
  rw [Finset.card_univ, Fintype.card_fun, card_nonzero_vectors, Fintype.card_coe] at h
  exact h

theorem coverSets_card (L u : ℕ) :
    (coverSets L u).card = ∑ j ∈ range (min L (u-2) + 1), L.choose j := by
  have heq : coverSets L u = (range (u - 2 + 1)).biUnion (fun j => (range L).powersetCard j) := by
    ext J
    simp only [coverSets, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨J.card, by omega, h1, rfl⟩
    · rintro ⟨j, hj, h1, rfl⟩
      exact ⟨h1, by omega⟩
  rw [heq, Finset.card_biUnion]
  · simp only [Finset.card_powersetCard, Finset.card_range]
    symm
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega
    · intro j hj hj'
      simp only [Finset.mem_range] at hj hj'
      apply Nat.choose_eq_zero_of_lt
      omega
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro J hi hj
    exact hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

/-- `Q = 2^q - 1`, the number of nonzero local factors. -/
def Qn (K : Type*) [Fintype K] : ℕ := 2 ^ Fintype.card K - 1

/-- `C_h = 2^h h^h` (Lemma 7). -/
def Ch (h : ℕ) : ℝ := (2:ℝ)^h * (h:ℝ)^h

/-- `A_{h,u}(L)` of Eq. (8). -/
def Aop (h Q L u : ℕ) : ℝ :=
  2 * (h:ℝ)^2 * Ch h * ((Q^(u-2)).choose u : ℝ) *
    ∑ j ∈ range (min L (u-2) + 1), (L.choose j : ℝ)

/-- `W_h(q,L)` of Eq. (9). -/
def Wt (h Q L : ℕ) : ℝ := Wabs h (Aop h Q L)

theorem Aop_nonneg (h Q L u : ℕ) : 0 ≤ Aop h Q L u := by
  unfold Aop Ch
  positivity

/-- Equation (8) for every subfamily of connected supports of size `u`. -/
theorem tensor_cover_bound (f : I → ℕ → K → F2) (L : ℕ) (hb : ∀ i j, f i j ≠ 0)
    (hinj : Function.Injective (prefixTensor f L)) (hK : 1 ≤ Fintype.card K)
    (h u : ℕ) (hu3 : 3 ≤ u) (huh : u ≤ h)
    (S : Finset (Finset I)) (hS : S ⊆ (activeSets (prefixTensor f L)).filter
      (fun U => U.card = u))
    (g : (I → Bool) → ℝ) (M : ℝ) (hg : IsPoly g h) (hM : 0 ≤ M) (hgb : ∀ y, |g y| ≤ M)
    (y : I → Bool) :
    |clusterLin S (ellC (prefixTensor f L)) g y| ≤ Aop h (Qn K) L u * M := by
  have hmem : ∀ U ∈ S, 3 ≤ U.card ∧ ConnR (prefixTensor f L) U ∧ U.card = u := by
    intro U hU
    have h1 := hS hU
    simp only [activeSets, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hQ : 1 ≤ Qn K := by
    unfold Qn
    have : 2 ≤ 2 ^ Fintype.card K := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Fintype.card K := Nat.pow_le_pow_right (by norm_num) hK
    omega
  have hbnd := cluster_cover_bound (coverSets L u) (blk f L) (vset f L) (tagOf f L) S
    (ellC (prefixTensor f L)) h u (Qn K ^ (u-2)) (Ch h) M (by omega) (by unfold Ch; positivity)
    hM (fun U hU => (hmem U hU).2.2)
    (fun U hU x => by
      have := ellC_bound (prefixTensor f L) U h (by rw [(hmem U hU).2.2]; exact huh) x
      unfold Ch
      exact this)
    (fun U hU => by
      unfold coverSets
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      have := connected_vset f L hb U (by have := (hmem U hU).1; omega) (hmem U hU).2.1
      have hc := (hmem U hU).2.2
      omega)
    (fun U hU i hi => blk_tag f L U (Finset.card_pos.mp (by have := (hmem U hU).1; omega)) i hi)
    (fun J hJ b => by
      have h1 := blk_card f L hb hinj J b
      have hJc := (Finset.mem_filter.mp hJ).2
      exact h1.trans (Nat.pow_le_pow_right hQ hJc))
    g hg hgb y
  rw [coverSets_card] at hbnd
  calc _ ≤ _ := hbnd
    _ = Aop h (Qn K) L u * M := by
      unfold Aop
      push_cast
      ring

/-- Theorem 1, norm part, for arbitrary subsets of binary pure tensors. -/
theorem tensor_norm_bound (f : I → ℕ → K → F2) (L : ℕ) (hb : ∀ i j, f i j ≠ 0)
    (hinj : Function.Injective (prefixTensor f L)) (hK : 1 ≤ Fintype.card K)
    (h : ℕ) (c : Coeff I) (hc : Degree c h) (M : ℝ) (hM : 0 ≤ M) (hbd : Bounded c M)
    (x : I → Bool) :
    |ambientEval x (canonicalCoeffs (prefixTensor f L) c)| ≤ Wt h (Qn K) L * M := by
  have hn : ∀ i, prefixTensor f L i ≠ 0 :=
    fun i => Nightfall.TensorCharacterV12.SourceGeometry.prefix_tensor_nonzero f hb i L
  apply abstract_norm_bound (prefixTensor f L) h (activeSets (prefixTensor f L))
  · intro U hU
    simp only [activeSets, Finset.mem_filter, Finset.mem_univ, true_and] at hU
    exact hU.1
  · exact ellC_vanish (prefixTensor f L) hn hinj
  · exact Aop_nonneg h (Qn K) L
  · intro u hu3 huh S hS g M' hg hM' hgb y
    exact tensor_cover_bound f L hb hinj hK h u hu3 huh S hS g M' hg hM' hgb y
  · exact hc
  · exact hM
  · exact hbd

end
end Nightfall.TC21
