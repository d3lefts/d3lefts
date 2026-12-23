import Nightfall.DiffPow
import Nightfall.Transverse
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Basic properties and block packing (v3 Proposition 2.4 (1)(2), Proposition 3.5)

* `obstruction_zero`, `obstruction_antitone` (CompSat), `obstruction_one`: Proposition 2.4 (1).
  `J_1(A) = I(A)` uses only that the pullback `Φ^*` is surjective.
* `obstruction_eq_bot`: Proposition 2.4 (2), `J_r(A) = 0` for `r > P`, `A ≠ ∅`, `K` infinite.
* `PacksBlocks`, `block_packing`: Proposition 3.5, `I(A)^r ⊆ J_r(A)` for a code with `r` pairwise
  disjoint interpolating blocks, over any field. The block maps may be any polynomial maps (the
  text takes them affine), so the statement here is slightly more general.
-/

open MvPolynomial Nightfall.Recoverability Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.Calculus

variable {K : Type*} [Field K] [DecidableEq K] {ι σ : Type*} [Fintype ι]

/-! ## Proposition 2.4 -/

theorem obstruction_zero (φ : ι → MvPolynomial σ K) (A : Set (σ → K)) :
    obstruction φ A 0 = ⊤ := by
  have : vanishingIdeal (editChain (encode φ '' A) 0) = ⊤ := by
    rw [eq_top_iff]; intro f _
    rw [mem_vanishingIdeal]; intro a ha; exact absurd ha (Set.notMem_empty a)
  rw [obstruction, this, Ideal.map_top]

theorem eval_encode (φ : ι → MvPolynomial σ K) (a : σ → K) (F : MvPolynomial ι K) :
    eval (encode φ a) F = eval a (aeval φ F) := by
  rw [eval_aeval_mv]; rfl

/-- **Proposition 2.4 (1), second half.** `J_1(A) = I(A)` when the pullback is surjective. -/
theorem obstruction_one (φ : ι → MvPolynomial σ K) (hφ : Function.Surjective (aeval (R := K) φ))
    (A : Set (σ → K)) : obstruction φ A 1 = vanishingIdeal A := by
  have hZ : editChain (encode φ '' A) 1 = encode φ '' A := by
    ext z
    simp only [editChain, editNbhd, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, hy, hd⟩
      have : z = y := by
        funext i
        by_contra hne
        have : 0 < hamming z y := by
          unfold hamming
          exact Finset.sum_pos' (fun _ _ => by split_ifs <;> omega)
            ⟨i, Finset.mem_univ _, by simp [hne]⟩
        omega
      exact this ▸ hy
    · intro hz; exact ⟨z, hz, by simp [hamming]⟩
  rw [obstruction, hZ]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, mem_vanishingIdeal]
    intro a ha
    rw [← eval_encode]
    exact (mem_vanishingIdeal _ _).mp hF _ ⟨a, ha, rfl⟩
  · intro f hf
    obtain ⟨F, rfl⟩ := hφ f
    refine Ideal.mem_map_of_mem _ ?_
    rw [mem_vanishingIdeal]
    rintro _ ⟨a, ha, rfl⟩
    rw [eval_encode]
    exact (mem_vanishingIdeal _ _).mp hf a ha

/-- **Proposition 2.4 (2).** Over an infinite field, `J_r(A) = 0` for `r > P` when `A ≠ ∅`. -/
theorem obstruction_eq_bot [Infinite K] (φ : ι → MvPolynomial σ K) {A : Set (σ → K)}
    (hA : A.Nonempty) {r : ℕ} (hr : Fintype.card ι < r) : obstruction φ A r = ⊥ := by
  obtain ⟨a, ha⟩ := hA
  have hZ : editChain (encode φ '' A) r = Set.univ := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    ext z
    simp only [editChain, editNbhd, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    refine ⟨encode φ a, ⟨a, ha, rfl⟩, ?_⟩
    have : hamming z (encode φ a) ≤ Fintype.card ι := by
      unfold hamming
      calc (∑ i, if z i = encode φ a i then 0 else 1) ≤ ∑ _i : ι, 1 :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = Fintype.card ι := by simp
    omega
  have hI : vanishingIdeal (Set.univ : Set (ι → K)) = ⊥ := by
    rw [eq_bot_iff]
    intro F hF
    rw [mem_vanishingIdeal] at hF
    rw [Ideal.mem_bot]
    exact MvPolynomial.funext fun x => by simpa using hF x (Set.mem_univ x)
  rw [obstruction, hZ, hI, Ideal.map_bot]

/-! ## Block packing -/

/-- `Φ` packs `d` interpolating blocks: pairwise disjoint coordinate sets `S k` and maps `L k`
that read only the coordinates in `S k` and invert the code, `L k ∘ Φ = id`. -/
def PacksBlocks (φ : ι → MvPolynomial σ K) (d : ℕ) : Prop :=
  ∃ (S : Fin d → Finset ι) (L : Fin d → σ → MvPolynomial ι K),
    (∀ k l, k ≠ l → Disjoint (S k) (S l)) ∧
    (∀ k j (x y : ι → K), (∀ i ∈ S k, x i = y i) → eval x (L k j) = eval y (L k j)) ∧
    (∀ k j, aeval φ (L k j) = X j)

theorem hamming_eq_card (x y : ι → K) :
    hamming x y = (Finset.univ.filter fun i => x i ≠ y i).card := by
  classical
  unfold hamming
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x i = y i <;> simp [h]

/-- Pigeonhole: fewer than `d` edits miss one of `d` disjoint blocks. -/
theorem exists_block_untouched {d : ℕ} (S : Fin d → Finset ι)
    (hS : ∀ k l, k ≠ l → Disjoint (S k) (S l)) (x y : ι → K) (h : hamming x y < d) :
    ∃ k, ∀ i ∈ S k, x i = y i := by
  classical
  by_contra hn
  simp only [not_exists, not_forall] at hn
  choose g hg hne using hn
  have hinj : Function.Injective g := by
    intro k l hkl
    by_contra hkl'
    exact Finset.disjoint_left.mp (hS k l hkl') (hg k) (hkl ▸ hg l)
  have hle : d ≤ (Finset.univ.filter fun i => x i ≠ y i).card := by
    have := Finset.card_le_card_of_injOn g (s := Finset.univ)
      (t := Finset.univ.filter fun i => x i ≠ y i)
      (fun k _ => by simp [hne k]) (fun k _ l _ h => hinj h)
    simpa using this
  rw [hamming_eq_card] at h
  omega

/-- **Proposition 3.5 (block packing).** If `Φ` packs `r` blocks then `I(A)^r ⊆ J_r(A)`, for every
set `A` over any field. -/
theorem block_packing (φ : ι → MvPolynomial σ K) {r : ℕ} (hφ : PacksBlocks φ r)
    (A : Set (σ → K)) : vanishingIdeal A ^ r ≤ obstruction φ A r := by
  classical
  obtain ⟨S, L, hS, hL, hinv⟩ := hφ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [obstruction_zero]; exact le_top
  -- agreement sets
  let V : Fin r → Set (ι → K) := fun k =>
    {z | ∃ a ∈ A, ∀ i ∈ S k, z i = encode φ a i}
  have hstep : ∀ k, vanishingIdeal A ≤ Ideal.map (aeval φ) (vanishingIdeal (V k)) := by
    intro k f hf
    have hG : aeval φ (aeval (L k) f) = f := by
      rw [MvPolynomial.aeval_eq_bind₁ (L k), MvPolynomial.aeval_bind₁]
      simp only [hinv]
      exact aeval_X_left_apply f
    rw [← hG]
    refine Ideal.mem_map_of_mem _ ?_
    rw [mem_vanishingIdeal]
    rintro z ⟨a, ha, hz⟩
    rw [eval_aeval_mv]
    have : (fun j => eval z (L k j)) = a := by
      funext j
      rw [hL k j z (encode φ a) hz, eval_encode, hinv]
      simp
    rw [this]
    exact (mem_vanishingIdeal _ _).mp hf a ha
  have hpow : vanishingIdeal A ^ r = ∏ _k : Fin r, vanishingIdeal A := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow]
  refine le_trans (prod_ideal_mono _ fun k _ => hstep k) ?_
  -- product of maps is the map of the product
  have hmap : ∀ s : Finset (Fin r), ∏ k ∈ s, Ideal.map (aeval φ) (vanishingIdeal (V k)) =
      Ideal.map (aeval φ) (∏ k ∈ s, vanishingIdeal (V k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Ideal.map_top]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Ideal.map_mul]
  rw [hmap]
  refine Ideal.map_mono (le_trans Ideal.prod_le_inf ?_)
  intro F hF
  rw [mem_vanishingIdeal]
  intro z hz
  obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hz' : z ∈ editNbhd (encode φ '' A) s := by
    have := hz; rw [hs] at this; exact this
  obtain ⟨y, ⟨a, ha, rfl⟩, hd⟩ := hz'
  obtain ⟨k, hk⟩ := exists_block_untouched S hS z (encode φ a) (by omega)
  have hFk : F ∈ vanishingIdeal (V k) := Finset.inf_le (f := fun k => vanishingIdeal (V k)) (Finset.mem_univ k) hF
  exact (mem_vanishingIdeal _ _).mp hFk z ⟨a, ha, hk⟩

end Nightfall.Calculus
