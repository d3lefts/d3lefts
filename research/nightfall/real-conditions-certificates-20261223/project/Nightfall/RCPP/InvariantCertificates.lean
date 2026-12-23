import Nightfall.RCPP.Collision

/-!
# Invariant multilinear certificates (RCPP Lemma 1.1 (b), sufficiency half of Thm 1.2 (2))

Let `Y` be an additive subgroup of words (the image `Φ(W)` of a linear possibility space). A
polynomial `F` in the word coordinates that is `Y`-translation invariant and whose monomials each
involve at least `r` distinct coordinates vanishes on the edit chain `Z_r(Y)` (all words within
`r - 1` edits of `Y`). Its pullback is therefore a certificate: `aeval φ F ∈ J_r(A)` whenever
`Φ(A) = Y`. In degree `r` these are the `U`-invariant multilinear forms of Lemma 1.1 (b); the
criterion of Thm 1.2 says that their restrictions decide saturation. Over any field.
-/

open MvPolynomial Nightfall.Recoverability Nightfall.Composition Nightfall.Calculus

set_option linter.unusedSectionVars false

namespace Nightfall.RCPP

variable {K : Type*} [Field K] [DecidableEq K] {ι σ : Type*} [Fintype ι] [DecidableEq ι]

/-- Every monomial of `F` involves at least `r` distinct coordinates. -/
def SpreadAtLeast (F : MvPolynomial ι K) (r : ℕ) : Prop :=
  ∀ m ∈ F.support, r ≤ m.support.card

/-- `F` is invariant under translation by `Y`. -/
def TranslationInvariant (F : MvPolynomial ι K) (Y : Set (ι → K)) : Prop :=
  ∀ y ∈ Y, ∀ z : ι → K, eval (z + y) F = eval z F

/-- The number of nonzero coordinates bounds the support of a word within `s` edits of `0`. -/
theorem eval_eq_zero_of_spread (F : MvPolynomial ι K) {r : ℕ} (hF : SpreadAtLeast F r)
    (e : ι → K) (he : (Finset.univ.filter fun i => e i ≠ 0).card < r) : eval e F = 0 := by
  rw [eval_eq]
  refine Finset.sum_eq_zero fun m hm => ?_
  -- some coordinate of `m` is a zero coordinate of `e`
  have hcard := hF m hm
  have : ¬ m.support ⊆ Finset.univ.filter fun i => e i ≠ 0 := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp this
  have hei : e i = 0 := by simpa using hni
  have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  rw [Finset.prod_eq_zero hi (by rw [hei, zero_pow hmi]), mul_zero]

theorem card_nonzero_sub_le_hamming (z y : ι → K) :
    (Finset.univ.filter fun i => (z - y) i ≠ 0).card = hamming z y := by
  unfold hamming
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : z i = y i <;> simp [h, sub_eq_zero]

/-- **Invariant spread polynomials vanish on the edit chain.** -/
theorem mem_vanishingIdeal_editChain {Y : Set (ι → K)} (F : MvPolynomial ι K) {r : ℕ}
    (hinv : TranslationInvariant F Y) (hF : SpreadAtLeast F r) :
    F ∈ vanishingIdeal (editChain Y r) := by
  rw [mem_vanishingIdeal]
  intro z hz
  cases r with
  | zero => exact absurd hz (Set.notMem_empty z)
  | succ s =>
    obtain ⟨y, hy, hd⟩ := hz
    have h1 : eval z F = eval (z - y) F := by
      have := hinv y hy (z - y)
      rwa [sub_add_cancel] at this
    rw [h1]
    apply eval_eq_zero_of_spread F hF
    rw [card_nonzero_sub_le_hamming]
    omega

/-- **Invariant spread certificates.** If `Φ(A) = Y`, the pullback of every `Y`-invariant
polynomial whose monomials use at least `r` coordinates lies in `J_r(A)`. -/
theorem aeval_mem_obstruction (φ : ι → MvPolynomial σ K) (A : Set (σ → K)) (F : MvPolynomial ι K)
    {r : ℕ} (hinv : TranslationInvariant F (encode φ '' A)) (hF : SpreadAtLeast F r) :
    aeval φ F ∈ obstruction φ A r :=
  Ideal.mem_map_of_mem _ (mem_vanishingIdeal_editChain F hinv hF)

/-- **Sufficiency half of the nonreduced criterion.** If the pullbacks of invariant spread
polynomials generate an ideal containing `I`, then `I ≤ J_r(A)`; with `I = I(W)^r` this is
saturation at budget `r`. -/
theorem le_obstruction_of_invariant_spread (φ : ι → MvPolynomial σ K) (A : Set (σ → K)) {r : ℕ}
    (I : Ideal (MvPolynomial σ K))
    (hI : I ≤ Ideal.span {g | ∃ F : MvPolynomial ι K, TranslationInvariant F (encode φ '' A) ∧
      SpreadAtLeast F r ∧ g = aeval φ F}) :
    I ≤ obstruction φ A r := by
  refine hI.trans (Ideal.span_le.mpr ?_)
  rintro g ⟨F, hinv, hF, rfl⟩
  exact aeval_mem_obstruction φ A F hinv hF

end Nightfall.RCPP
