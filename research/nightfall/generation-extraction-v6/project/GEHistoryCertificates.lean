import GELegalJointOptimum

/-! The manuscript's certificate tables indexed by actual partial
assignments. The constraints below are multiplied by the mass of the
current history, so that zero-probability children vanish exactly.
At positive mass they are the normalized conditional inequalities. -/
namespace Nightfall.GEv6
open Finset
section
variable {X : Type*} {I A : Type} [Fintype X] [Fintype I] [Fintype A]
  [DecidableEq A] [DecidableEq I]

noncomputable def historyMass (obs : I → X → A) (p : X → ℝ)
    (h : I → Option A) : X → ℝ := by
  classical
  exact fun x => if ∀ i a, h i = some a → obs i x = a then p x else 0

theorem history_mass_empty (obs : I → X → A) (p : X → ℝ) :
    historyMass obs p (fun _ => none) = p := by
  classical
  funext x
  simp [historyMass]

theorem history_mass_nonneg (obs : I → X → A) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h : I → Option A) :
    ∀ x, 0 ≤ historyMass obs p h x := by
  classical
  intro x
  unfold historyMass
  split <;> simp_all

theorem history_mass_child (obs : I → X → A) (p : X → ℝ)
    (h : I → Option A) (i : I) (a : A) (hi : h i = none) :
    historyMass obs p (recordRead h i a) =
      restrictMass obs (historyMass obs p h) i a := by
  classical
  funext x
  have he : (∀ j b, recordRead h i a j = some b → obs j x = b) ↔
      obs i x = a ∧ (∀ j b, h j = some b → obs j x = b) := by
    constructor
    · intro hh
      refine ⟨hh i a (by simp [recordRead]),?_⟩
      intro j b hj
      by_cases hji : j = i
      · subst j
        rw [hi] at hj
        contradiction
      · exact hh j b (by simpa [recordRead,hji] using hj)
    · rintro ⟨ha,hh⟩ j b hj
      by_cases hji : j = i
      · subst j
        have hab : a = b := by simpa [recordRead] using hj
        exact ha.trans hab
      · exact hh j b (by simpa [recordRead,hji] using hj)
  unfold historyMass restrictMass
  rw [he]
  by_cases ha : obs i x = a <;> simp [ha]

abbrev HistoryTable (I A : Type) := (I → Option A) → ℕ → ℝ

def HistoryLowerCertificate (obs : I → X → A) (p f : X → ℝ)
    (L : HistoryTable I A) : Prop :=
  (∀ h n, mass (historyMass obs p h) * L h n ≤ varianceMass (historyMass obs p h) f) ∧
  (∀ h n i, h i = none →
    mass (historyMass obs p h) * L h (n+1) ≤
      ∑ a, mass (historyMass obs p (recordRead h i a)) * L (recordRead h i a) n)

def HistoryUpperCertificate (obs : I → X → A) (p f : X → ℝ)
    (U : HistoryTable I A) : Prop :=
  (∀ h n, 0 ≤ mass (historyMass obs p h) * U h n) ∧
  (∀ h n i, h i = none →
    readGain obs f (historyMass obs p h) i +
      (∑ a, mass (historyMass obs p (recordRead h i a)) * U (recordRead h i a) n) ≤
      mass (historyMass obs p h) * U h (n+1))

theorem history_lower_sound (obs : I → X → A) (p f : X → ℝ)
    (L : HistoryTable I A) (hL : HistoryLowerCertificate obs p f L)
    (hp : ∀ x, 0 ≤ p x) :
    ∀ (n : ℕ) (h : I → Option A) (t : ReadTree I A),
      Fits n t → LegalReadHistory h t →
      mass (historyMass obs p h)*L h n ≤ treeLoss obs f (historyMass obs p h) t := by
  intro n
  induction n with
  | zero =>
    intro h t ht hl
    cases t with
    | stop a =>
      exact (hL.1 h 0).trans (mean_optimal_all _ f a (history_mass_nonneg obs p hp h))
    | read i next => exact False.elim ht
  | succ n ih =>
    intro h t ht hl
    cases t with
    | stop a =>
      exact (hL.1 h (n+1)).trans (mean_optimal_all _ f a (history_mass_nonneg obs p hp h))
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change h i = none ∧ ∀ a, LegalReadHistory (recordRead h i a) (next a) at hl
      change mass (historyMass obs p h)*L h (n+1) ≤
        ∑ a, treeLoss obs f (restrictMass obs (historyMass obs p h) i a) (next a)
      apply (hL.2 h n i hl.1).trans
      apply Finset.sum_le_sum
      intro a _
      rw [← history_mass_child obs p h i a hl.1]
      exact ih _ _ (ht a) (hl.2 a)

theorem history_upper_sound (obs : I → X → A) (p f : X → ℝ)
    (U : HistoryTable I A) (hU : HistoryUpperCertificate obs p f U) :
    ∀ (n : ℕ) (h : I → Option A) (t : ReadTree I A),
      Fits n t → LegalReadHistory h t →
      treeGain obs f (historyMass obs p h) t ≤ mass (historyMass obs p h)*U h n := by
  intro n
  induction n with
  | zero =>
    intro h t ht hl
    cases t with
    | stop a => exact hU.1 h 0
    | read i next => exact False.elim ht
  | succ n ih =>
    intro h t ht hl
    cases t with
    | stop a => exact hU.1 h (n+1)
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change h i = none ∧ ∀ a, LegalReadHistory (recordRead h i a) (next a) at hl
      change readGain obs f (historyMass obs p h) i +
        (∑ a, treeGain obs f (restrictMass obs (historyMass obs p h) i a) (next a)) ≤ _
      apply le_trans (add_le_add_left (Finset.sum_le_sum (fun a _ => ?_)) _)
        (hU.2 h n i hl.1)
      rw [← history_mass_child obs p h i a hl.1]
      exact ih _ _ (ht a) (hl.2 a)

noncomputable def exactHistoryLower (obs : I → X → A) (p f : X → ℝ) :
    HistoryTable I A := fun h n =>
  bestRisk obs f (historyMass obs p h) n / mass (historyMass obs p h)

noncomputable def exactHistoryUpper (obs : I → X → A) (p f : X → ℝ) :
    HistoryTable I A := fun h n =>
  bestGain obs f (historyMass obs p h) n / mass (historyMass obs p h)

theorem zero_mass_best_risk (obs : I → X → A) (q f : X → ℝ) (n : ℕ)
    (hq : ∀ x, 0 ≤ q x) (hz : mass q = 0) :
    bestRisk obs f q n = 0 := by
  have he := zero_mass_atoms q hq hz
  have hq0 : q = fun _ => 0 := funext he
  unfold bestRisk
  rw [hq0]
  exact legal_zero_tree_loss obs f _

theorem exact_history_lower_scale (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h : I → Option A) (n : ℕ) :
    mass (historyMass obs p h)*exactHistoryLower obs p f h n =
      bestRisk obs f (historyMass obs p h) n := by
  unfold exactHistoryLower
  by_cases hz : mass (historyMass obs p h) = 0
  · rw [hz,zero_mul,zero_mass_best_risk obs _ f n (history_mass_nonneg obs p hp h) hz]
  · field_simp [hz]

theorem exact_history_upper_scale (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h : I → Option A) (n : ℕ) :
    mass (historyMass obs p h)*exactHistoryUpper obs p f h n =
      bestGain obs f (historyMass obs p h) n := by
  unfold exactHistoryUpper
  by_cases hz : mass (historyMass obs p h) = 0
  · have hq := history_mass_nonneg obs p hp h
    have he := zero_mass_atoms _ hq hz
    rw [hz,zero_mul]
    unfold bestGain varianceMass
    rw [zero_mass_best_risk obs _ f n hq hz]
    simp [loss,he]
  · field_simp [hz]

theorem exact_history_lower_certificate (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) :
    HistoryLowerCertificate obs p f (exactHistoryLower obs p f) := by
  constructor
  · intro h n
    rw [exact_history_lower_scale obs p f hp]
    exact bellman_stop_bound obs f _ n (history_mass_nonneg obs p hp h)
  · intro h n i hi
    simp only [exact_history_lower_scale obs p f hp, history_mass_child obs p h i _ hi]
    exact bellman_read_bound obs f _ n i (history_mass_nonneg obs p hp h)

theorem exact_history_upper_certificate (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) :
    HistoryUpperCertificate obs p f (exactHistoryUpper obs p f) := by
  constructor
  · intro h n
    rw [exact_history_upper_scale obs p f hp]
    exact (bestGain_certificate obs f).1 _ n (history_mass_nonneg obs p hp h)
  · intro h n i hi
    simp only [exact_history_upper_scale obs p f hp, history_mass_child obs p h i _ hi]
    exact (bestGain_certificate obs f).2 _ n i (history_mass_nonneg obs p hp h)

theorem history_tables_attain (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : mass p = 1) (n : ℕ) :
    HistoryLowerCertificate obs p f (exactHistoryLower obs p f) ∧
    HistoryUpperCertificate obs p f (exactHistoryUpper obs p f) ∧
    exactHistoryLower obs p f (fun _ => none) n = bestRisk obs f p n ∧
    exactHistoryUpper obs p f (fun _ => none) n = bestGain obs f p n := by
  refine ⟨exact_history_lower_certificate obs p f hp,
    exact_history_upper_certificate obs p f hp, ?_,?_⟩
  · have h := exact_history_lower_scale obs p f hp (fun _ => none) n
    rw [history_mass_empty, hp1, one_mul] at h
    exact h
  · have h := exact_history_upper_scale obs p f hp (fun _ => none) n
    rw [history_mass_empty, hp1, one_mul] at h
    exact h

end
end Nightfall.GEv6
