import GEHistoryCertificates

/-! Translate the mass-scaled history certificate into precisely the
conditional variance, read probabilities and conditional gain used in
the manuscript. No lower bound on the history probability is needed. -/
namespace Nightfall.GEv6
open Finset
section
variable {X : Type*} {I A : Type} [Fintype X] [Fintype I] [Fintype A]
  [DecidableEq A] [DecidableEq I]

noncomputable def normalizedBelief (q : X → ℝ) : X → ℝ :=
  fun x => q x / mass q

theorem normalized_belief_total (q : X → ℝ) (hm : mass q ≠ 0) :
    mass (normalizedBelief q) = 1 := by
  change (∑ x, q x / mass q) = 1
  rw [← Finset.sum_div]
  exact div_self hm

theorem normalized_belief_nonnegative (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) :
    ∀ x, 0 ≤ normalizedBelief q x := by
  intro x
  exact div_nonneg (hq x) (Finset.sum_nonneg fun y _ => hq y)

theorem normalized_belief_mean (q f : X → ℝ) (hm : mass q ≠ 0) :
    mean (normalizedBelief q) f = mean q f := by
  unfold mean
  rw [normalized_belief_total q hm, div_one]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  unfold normalizedBelief
  ring

theorem normalized_belief_loss (q f : X → ℝ) (a : ℝ) :
    loss (normalizedBelief q) f a = loss q f a / mass q := by
  unfold loss
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  unfold normalizedBelief
  ring

theorem normalized_belief_variance (q f : X → ℝ) (hm : mass q ≠ 0) :
    varianceMass (normalizedBelief q) f = varianceMass q f / mass q := by
  unfold varianceMass
  rw [normalized_belief_mean q f hm, normalized_belief_loss]

theorem normalized_belief_read_probability (obs : I → X → A)
    (q : X → ℝ) (i : I) (a : A) :
    mass (restrictMass obs (normalizedBelief q) i a) =
      mass (restrictMass obs q i a) / mass q := by
  unfold mass restrictMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : obs i x = a <;> simp [h,normalizedBelief,mass]

noncomputable def conditionalHistoryProb (obs : I → X → A) (p : X → ℝ)
    (h : I → Option A) (i : I) (a : A) : ℝ :=
  mass (historyMass obs p (recordRead h i a)) / mass (historyMass obs p h)

theorem history_probability_is_conditional (obs : I → X → A) (p : X → ℝ)
    (h : I → Option A) (i : I) (a : A) (hi : h i = none) :
    conditionalHistoryProb obs p h i a =
      mass (restrictMass obs (normalizedBelief (historyMass obs p h)) i a) := by
  rw [normalized_belief_read_probability, ← history_mass_child obs p h i a hi]
  rfl

noncomputable def conditionalHistoryGain (obs : I → X → A) (p f : X → ℝ)
    (h : I → Option A) (i : I) : ℝ :=
  ∑ a, conditionalHistoryProb obs p h i a *
    (mean (historyMass obs p (recordRead h i a)) f -
      mean (historyMass obs p h) f)^2

theorem history_gain_normalization (obs : I → X → A) (p f : X → ℝ)
    (h : I → Option A) (i : I) (hi : h i = none) :
    conditionalHistoryGain obs p f h i =
      readGain obs (historyMass obs p h) f i / mass (historyMass obs p h) := by
  unfold conditionalHistoryGain conditionalHistoryProb readGain
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [history_mass_child obs p h i a hi]
  ring

theorem history_weighted_table_normalization (obs : I → X → A) (p : X → ℝ)
    (L : HistoryTable I A) (h : I → Option A) (i : I) (n : ℕ) :
    (∑ a, conditionalHistoryProb obs p h i a * L (recordRead h i a) n) =
    (∑ a, mass (historyMass obs p (recordRead h i a)) * L (recordRead h i a) n) /
      mass (historyMass obs p h) := by
  unfold conditionalHistoryProb
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The lower certificate inequalities exactly in the positive-history
conditional units of Theorem 12.1. -/
theorem lower_certificate_conditional (obs : I → X → A) (p f : X → ℝ)
    (L : HistoryTable I A) (hL : HistoryLowerCertificate obs p f L)
    (h : I → Option A) (n : ℕ) (hm : 0 < mass (historyMass obs p h)) :
    L h n ≤ varianceMass (normalizedBelief (historyMass obs p h)) f ∧
    ∀ i, h i = none →
      L h (n+1) ≤ ∑ a, conditionalHistoryProb obs p h i a * L (recordRead h i a) n := by
  constructor
  · rw [normalized_belief_variance _ _ hm.ne']
    apply (le_div_iff₀ hm).2
    simpa [mul_comm] using hL.1 h n
  · intro i hi
    rw [history_weighted_table_normalization]
    apply (le_div_iff₀ hm).2
    simpa [mul_comm] using hL.2 h n i hi

theorem upper_certificate_conditional (obs : I → X → A) (p f : X → ℝ)
    (U : HistoryTable I A) (hU : HistoryUpperCertificate obs p f U)
    (h : I → Option A) (n : ℕ) (hm : 0 < mass (historyMass obs p h)) :
    0 ≤ U h n ∧
    ∀ i, h i = none →
      conditionalHistoryGain obs p f h i +
        (∑ a, conditionalHistoryProb obs p h i a * U (recordRead h i a) n) ≤
      U h (n+1) := by
  constructor
  · exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using hU.1 h n) hm
  · intro i hi
    rw [history_gain_normalization obs p f h i hi,history_weighted_table_normalization,← add_div]
    apply (div_le_iff₀ hm).2
    simpa [mul_comm] using hU.2 h n i hi

end
end Nightfall.GEv6
