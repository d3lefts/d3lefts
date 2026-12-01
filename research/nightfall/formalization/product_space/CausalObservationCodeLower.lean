import PaperIWynerAttainment
import SynthesisWynerEntropy

/-! Code lower-bound components for Proposition 7.2.
The exact Wyner entropy identity is established for a source supported
on a code with no distance-one pairs. The random linear-code existence
and quadratic affine-fiber bias proof remain separate obligations. -/
namespace Nightfall.CausalObservation
open Finset
open Nightfall.Route1Polylog
open Nightfall.ProductSpace.Transfer
open Nightfall.SynthesisWynerEntropy
open Nightfall.ProductSpace.Mixture

variable {ι α : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Nonempty α]

/-- No two positive source atoms differ in just one coordinate. -/
def IsolatedSupport (ν : (ι → α) → ℝ) : Prop :=
  ∀ x, 0 < ν x → ∀ i a, a ≠ x i → ν (Function.update x i a) = 0

theorem isolated_product_entropy (ν : (ι → α) → ℝ)
    (hiso : IsolatedSupport ν)
    (p : ι → α → ℝ) (hp0 : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1)
    (hsupp : ∀ x, 0 < prodMass p x → 0 < ν x) :
    Hent (prodMass p) = 0 := by
  classical
  have ht := prodMass_total p hp1
  have hex : ∃ x, 0 < prodMass p x := by
    by_contra! hh
    have hz : ∀ x, prodMass p x = 0 := fun x =>
      le_antisymm (hh x) (product_mass_nonneg p hp0 x)
    simp [hz] at ht
  obtain ⟨x,hx⟩ := hex
  have hpcoord := (product_mass_pos_iff p hp0 x).mp hx
  have hz : ∀ i a, a ≠ x i → p i a = 0 := by
    intro i a ha
    by_contra hne
    have hap : 0 < p i a := lt_of_le_of_ne (hp0 i a) (Ne.symm hne)
    have hpos : 0 < prodMass p (Function.update x i a) := by
      apply (product_mass_pos_iff p hp0 _).mpr
      intro j
      by_cases hj : j = i
      · subst j; simpa using hap
      · simpa [Function.update_of_ne hj] using hpcoord j
    have h := hsupp _ hpos
    rw [hiso x (hsupp x hx) i a ha] at h
    exact (lt_irrefl 0) h
  have hyzero : ∀ y, y ≠ x → prodMass p y = 0 := by
    intro y hy
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by
      by_contra! hh
      exact hy (funext hh)
    unfold prodMass
    exact Finset.prod_eq_zero (mem_univ i) (hz i (y i) hi)
  have hx1 : prodMass p x = 1 := by
    rw [Finset.sum_eq_single x] at ht
    · exact ht
    · intro y _ hy; exact hyzero y hy
    · simp
  unfold Hent
  apply Finset.sum_eq_zero
  intro y _
  by_cases hy : y = x
  · subst y; simp [hx1,Real.negMulLog]
  · simp [hyzero y hy,Real.negMulLog]

/-- Exact general-latent Wyner common information equals Shannon
entropy for every normalized finite source with isolated support. -/
theorem isolated_wyner_eq_entropy (ν : (ι → α) → ℝ)
    (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
    (hiso : IsolatedSupport ν) :
    wynerGen ν = Hent ν := by
  classical
  obtain ⟨k,w,Q,hw0,hw1,hQ0,hQ1,hm,he⟩ := wynerGen_attained ν hν0 hν1
  have hmix : Hent ν = Hent (fun x => ∑ θ, w θ*prodMass (Q θ) x) := by
    congr 1
    funext x
    exact hm x
  have hsum : (∑ θ, w θ*Hent (prodMass (Q θ))) = 0 := by
    apply Finset.sum_eq_zero
    intro θ _
    by_cases hz : w θ = 0
    · simp [hz]
    · have hw : 0 < w θ := lt_of_le_of_ne (hw0 θ) (Ne.symm hz)
      have hs : ∀ x, 0 < prodMass (Q θ) x → 0 < ν x := by
        intro x hx
        rw [hm x]
        exact (mul_pos hw hx).trans_le (Finset.single_le_sum
          (fun j _ => mul_nonneg (hw0 j) (product_mass_nonneg (Q j) (hQ0 j) x))
          (mem_univ θ))
      rw [isolated_product_entropy ν hiso (Q θ) (hQ0 θ) (hQ1 θ) hs,mul_zero]
  rw [he,mutInfo_eq Q hQ1 w hw1,← hmix,hsum,sub_zero]

/-- Hamming distance with the actual original-coordinate alphabet. -/
def ham (x y : ι → α) : ℕ := (univ.filter fun i => x i ≠ y i).card

theorem ham_triangle (x y z : ι → α) : ham x z ≤ ham x y+ham y z := by
  classical
  have hsub : (univ.filter fun i => x i ≠ z i) ⊆
      (univ.filter fun i => x i ≠ y i) ∪ (univ.filter fun i => y i ≠ z i) := by
    intro i hi
    have hne := (mem_filter.mp hi).2
    by_cases hxy : x i = y i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun hyz => hne (hxy.trans hyz)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hxy⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

theorem ham_update_le (x : ι → α) (i : ι) (a : α) :
    ham x (Function.update x i a) ≤ 1 := by
  classical
  have hs : (univ.filter fun j => x j ≠ Function.update x i a j) ⊆ {i} := by
    intro j hj
    by_contra h
    have hne : j ≠ i := by simpa using h
    exact (mem_filter.mp hj).2 (by simp [Function.update_of_ne hne])
  exact (card_le_card hs).trans (by simp)

theorem ham_isolated_support (ν : (ι → α) → ℝ)
    (hν0 : ∀ x, 0 ≤ ν x)
    (hd : ∀ x y, 0 < ν x → 0 < ν y → x ≠ y → 2 ≤ ham x y) :
    IsolatedSupport ν := by
  intro x hx i a ha
  apply le_antisymm _ (hν0 _)
  by_contra! hh
  have hne : x ≠ Function.update x i a := by
    intro he
    have hi := congrFun he i
    exact ha (by simpa using hi.symm)
  have h := hd x _ hx hh hne
  have h' := ham_update_le x i a
  omega

#print axioms Nightfall.CausalObservation.isolated_product_entropy
#print axioms Nightfall.CausalObservation.isolated_wyner_eq_entropy
#print axioms Nightfall.CausalObservation.ham_triangle
#print axioms Nightfall.CausalObservation.ham_isolated_support
end Nightfall.CausalObservation
