import CausalObservationOscillation

namespace Nightfall.CausalObservation

open Finset
open Nightfall.ProductSpace.RowBound

variable {ι α : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [LinearOrder α] [OrderBot α] [OrderTop α]

/-- The full fractional row constraint of §6.1, before taking a section. -/
def FullRowCost (g : (ι → α) → ℝ) (K : ℝ) : Prop :=
  ∀ x, ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ K ∧
    ∀ y, |g x - g y| ≤ ∑ i ∈ disagree x y, w i

/-- Ordered increments decrease in the other coordinates. The updated
coordinate is overwritten on both sides, so its initial value is irrelevant. -/
def DecreasingDifferences (g : (ι → α) → ℝ) : Prop :=
  ∀ i a b, a ≤ b → ∀ x y, x ≤ y →
    g (Function.update y i b) - g (Function.update y i a) ≤
    g (Function.update x i b) - g (Function.update x i a)

private theorem singleton_row (g : (ι → α) → ℝ) (x : ι → α)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ y, |g x - g y| ≤ ∑ i ∈ disagree x y, w i)
    (i : ι) (a : α) : |g x - g (Function.update x i a)| ≤ w i := by
  classical
  refine (hr _).trans ?_
  have hs : disagree x (Function.update x i a) ⊆ {i} := by
    intro j hj
    by_contra hn
    have hji : j ≠ i := by simpa using hn
    exact (mem_disagree _ _ _).mp hj
      (by simp [Function.update_of_ne hji])
  calc
    _ ≤ ∑ j ∈ ({i} : Finset ι), w j :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hw j)
    _ = w i := by simp

/-- An envelope derived from bounds on all ordered increments. -/
private theorem envelope_of_increments (g : (ι → α) → ℝ) (D : ι → ℝ)
    (hD : ∀ i, 0 ≤ D i)
    (h : ∀ i (a b : α), a ≤ b → ∀ x : ι → α,
      |g (Function.update x i b) - g (Function.update x i a)| ≤ D i) :
    Envelope g D := by
  refine ⟨hD, ?_⟩
  intro i x a
  rcases le_total (x i) a with hia | hai
  · have h1 := h i (x i) a hia x
    rw [Function.update_eq_self, abs_sub_comm] at h1
    exact h1
  · have h1 := h i a (x i) hai x
    rwa [Function.update_eq_self] at h1

/-- Proposition 6.1: arbitrary finite chains. Two anchor rows bound
every ordered increment at each end of the context order. -/
theorem decreasing_differences_envelope_four (g : (ι → α) → ℝ)
    (K : ℝ) (hr : FullRowCost g K) (hd : DecreasingDifferences g) :
    ∃ D : ι → ℝ, Envelope g D ∧ (∑ i, D i) ≤ 4*K := by
  classical
  obtain ⟨w, hw, hws, hwrow⟩ := hr ⊥
  obtain ⟨v, hv, hvs, hvrow⟩ := hr ⊤
  let D : ι → ℝ := fun i => 2*(w i+v i)
  refine ⟨D, envelope_of_increments g D (fun i => by dsimp [D]; positivity) ?_, ?_⟩
  · intro i a b hab x
    have hl := hd i a b hab x (⊤ : ι → α) le_top
    have hu := hd i a b hab (⊥ : ι → α) x bot_le
    have hwa := abs_le.mp (singleton_row g ⊥ w hw hwrow i a)
    have hwb := abs_le.mp (singleton_row g ⊥ w hw hwrow i b)
    have hva := abs_le.mp (singleton_row g ⊤ v hv hvrow i a)
    have hvb := abs_le.mp (singleton_row g ⊤ v hv hvrow i b)
    apply abs_le.mpr
    constructor <;> dsimp [D] <;> linarith [hw i, hv i]
  · dsimp [D]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    linarith

/-- Proposition 6.1: binary chains. Each extreme-context increment is
paid by just one singleton change, rather than two. -/
theorem decreasing_differences_envelope_two (g : (ι → α) → ℝ)
    (K : ℝ) (hr : FullRowCost g K) (hd : DecreasingDifferences g)
    (hb : ∀ a : α, a = ⊥ ∨ a = ⊤) :
    ∃ D : ι → ℝ, Envelope g D ∧ (∑ i, D i) ≤ 2*K := by
  classical
  obtain ⟨w, hw, hws, hwrow⟩ := hr ⊥
  obtain ⟨v, hv, hvs, hvrow⟩ := hr ⊤
  let D : ι → ℝ := fun i => w i+v i
  refine ⟨D, envelope_of_increments g D (fun i => add_nonneg (hw i) (hv i)) ?_, ?_⟩
  · intro i a b hab x
    by_cases he : a = b
    · subst b
      simp [D, add_nonneg (hw i) (hv i)]
    have ha : a = ⊥ := by
      rcases hb a with h | h
      · exact h
      · subst a
        exact (he (le_antisymm le_top hab).symm).elim
    have hb' : b = ⊤ := by
      rcases hb b with h | h
      · subst b
        exact (he (le_antisymm hab bot_le)).elim
      · exact h
    subst a
    subst b
    have hl := hd i (⊥ : α) ⊤ bot_le x (⊤ : ι → α) le_top
    have hu := hd i (⊥ : α) ⊤ bot_le (⊥ : ι → α) x bot_le
    have hbot : Function.update (⊥ : ι → α) i ⊥ = ⊥ := by
      funext j
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
    have htop : Function.update (⊤ : ι → α) i ⊤ = ⊤ := by
      funext j
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
    rw [htop] at hl
    rw [hbot] at hu
    have h1 := abs_le.mp (singleton_row g ⊥ w hw hwrow i ⊤)
    have h2 := abs_le.mp (singleton_row g ⊤ v hv hvrow i ⊥)
    apply abs_le.mpr
    constructor <;> dsimp [D] <;> linarith [hw i, hv i]
  · dsimp [D]
    rw [Finset.sum_add_distrib]
    linarith

/-- Proposition 6.1: nondecreasing sections. Only the bottom row is needed. -/
theorem decreasing_differences_envelope_one (g : (ι → α) → ℝ)
    (K : ℝ) (hr : FullRowCost g K) (hd : DecreasingDifferences g)
    (hm : Monotone g) :
    ∃ D : ι → ℝ, Envelope g D ∧ (∑ i, D i) ≤ K := by
  classical
  obtain ⟨w, hw, hws, hwrow⟩ := hr ⊥
  refine ⟨w, envelope_of_increments g w hw ?_, hws⟩
  intro i a b hab x
  have updmono (z : ι → α) (s t : α) (hst : s ≤ t) :
      Function.update z i s ≤ Function.update z i t := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hst
    · simp [Function.update_of_ne hj]
  have hn := hm (updmono x a b hab)
  have hu := hd i a b hab (⊥ : ι → α) x bot_le
  have h1 := hm (updmono (⊥ : ι → α) (⊥ : α) a bot_le)
  have h2 := hm (updmono (⊥ : ι → α) b (⊤ : α) le_top)
  have hbot : Function.update (⊥ : ι → α) i ⊥ = ⊥ := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
  rw [hbot] at h1
  have hrow := abs_le.mp (singleton_row g ⊥ w hw hwrow i ⊤)
  rw [abs_of_nonneg (sub_nonneg.mpr hn)]
  linarith [hrow.1]

#print axioms Nightfall.CausalObservation.decreasing_differences_envelope_one
#print axioms Nightfall.CausalObservation.decreasing_differences_envelope_two
#print axioms Nightfall.CausalObservation.decreasing_differences_envelope_four

end Nightfall.CausalObservation
