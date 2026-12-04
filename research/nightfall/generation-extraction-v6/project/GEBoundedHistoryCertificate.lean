import GEManuscriptBellman

/-! The exact finite-budget table scope in Theorem 12.1.
No inequalities are imposed at a remaining budget greater than Q.
The attaining tables match a legal continuation from every history,
not merely from the empty root. -/
namespace Nightfall.GEv6
open Finset
section
variable {X : Type*} {I A : Type} [Fintype X] [Fintype I] [Fintype A]
  [DecidableEq A] [DecidableEq I]

def BoundedHistoryLower (obs : I → X → A) (p f : X → ℝ)
    (Q : ℕ) (L : HistoryTable I A) : Prop :=
  (∀ h n, n ≤ Q → 0 < mass (historyMass obs p h) →
    L h n ≤ varianceMass (normalizedBelief (historyMass obs p h)) f) ∧
  (∀ h n i, n+1 ≤ Q → 0 < mass (historyMass obs p h) → h i = none →
    L h (n+1) ≤ ∑ a, conditionalHistoryProb obs p h i a * L (recordRead h i a) n)

def BoundedHistoryUpper (obs : I → X → A) (p f : X → ℝ)
    (Q : ℕ) (U : HistoryTable I A) : Prop :=
  (∀ h n, n ≤ Q → 0 < mass (historyMass obs p h) → 0 ≤ U h n) ∧
  (∀ h n i, n+1 ≤ Q → 0 < mass (historyMass obs p h) → h i = none →
    conditionalHistoryGain obs p f h i +
      (∑ a, conditionalHistoryProb obs p h i a * U (recordRead h i a) n) ≤ U h (n+1))

theorem bounded_lower_stop_scaled (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (Q : ℕ) (L : HistoryTable I A)
    (hL : BoundedHistoryLower obs p f Q L) (h : I → Option A) (n : ℕ) (hn : n ≤ Q) :
    mass (historyMass obs p h)*L h n ≤ varianceMass (historyMass obs p h) f := by
  have hm : 0 ≤ mass (historyMass obs p h) :=
    Finset.sum_nonneg fun x _ => history_mass_nonneg obs p hp h x
  rcases hm.eq_or_lt with hz | hpos
  · rw [← hz,zero_mul,history_zero_variance obs p f hp h hz.symm]
  · have hv := hL.1 h n hn hpos
    rw [normalized_belief_variance _ _ hpos.ne'] at hv
    simpa [mul_comm] using (le_div_iff₀ hpos).mp hv

theorem bounded_lower_read_scaled (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (Q : ℕ) (L : HistoryTable I A)
    (hL : BoundedHistoryLower obs p f Q L) (h : I → Option A) (n : ℕ)
    (hn : n+1 ≤ Q) (i : I) (hi : h i = none) :
    mass (historyMass obs p h)*L h (n+1) ≤
      ∑ a, mass (historyMass obs p (recordRead h i a))*L (recordRead h i a) n := by
  have hm : 0 ≤ mass (historyMass obs p h) :=
    Finset.sum_nonneg fun x _ => history_mass_nonneg obs p hp h x
  rcases hm.eq_or_lt with hz | hpos
  · rw [← hz,zero_mul]
    simp only [history_zero_child_mass obs p hp h hz.symm i _ hi,zero_mul,
      Finset.sum_const_zero,le_refl]
  · have hv := hL.2 h n i hn hpos hi
    rw [history_weighted_table_normalization] at hv
    simpa [mul_comm] using (le_div_iff₀ hpos).mp hv

theorem bounded_upper_stop_scaled (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (Q : ℕ) (U : HistoryTable I A)
    (hU : BoundedHistoryUpper obs p f Q U) (h : I → Option A) (n : ℕ) (hn : n ≤ Q) :
    0 ≤ mass (historyMass obs p h)*U h n := by
  have hm : 0 ≤ mass (historyMass obs p h) :=
    Finset.sum_nonneg fun x _ => history_mass_nonneg obs p hp h x
  rcases hm.eq_or_lt with hz | hpos
  · rw [← hz,zero_mul]
  · exact mul_nonneg hpos.le (hU.1 h n hn hpos)

theorem bounded_upper_read_scaled (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (Q : ℕ) (U : HistoryTable I A)
    (hU : BoundedHistoryUpper obs p f Q U) (h : I → Option A) (n : ℕ)
    (hn : n+1 ≤ Q) (i : I) (hi : h i = none) :
    readGain obs (historyMass obs p h) f i +
      (∑ a, mass (historyMass obs p (recordRead h i a))*U (recordRead h i a) n) ≤
      mass (historyMass obs p h)*U h (n+1) := by
  have hm : 0 ≤ mass (historyMass obs p h) :=
    Finset.sum_nonneg fun x _ => history_mass_nonneg obs p hp h x
  rcases hm.eq_or_lt with hz | hpos
  · rw [history_zero_read_gain obs p f hp h hz.symm i hi]
    simp only [history_zero_child_mass obs p hp h hz.symm i _ hi,zero_mul,
      Finset.sum_const_zero,add_zero]
    rw [← hz,zero_mul]
  · have hv := hU.2 h n i hn hpos hi
    rw [history_gain_normalization obs p f h i hi,history_weighted_table_normalization,
      ← add_div] at hv
    simpa [mul_comm] using (div_le_iff₀ hpos).mp hv

theorem bounded_history_lower_sound_mass (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (Q : ℕ) (L : HistoryTable I A)
    (hL : BoundedHistoryLower obs p f Q L) :
    ∀ (n : ℕ) (h : I → Option A) (t : ReadTree I A),
      n ≤ Q → Fits n t → LegalReadHistory h t →
      mass (historyMass obs p h)*L h n ≤ treeLoss obs f (historyMass obs p h) t := by
  intro n
  induction n with
  | zero =>
    intro h t hn ht hl
    cases t with
    | stop a =>
      exact (bounded_lower_stop_scaled obs p f hp Q L hL h 0 hn).trans
        (mean_optimal_all _ f a (history_mass_nonneg obs p hp h))
    | read i next => exact False.elim ht
  | succ n ih =>
    intro h t hn ht hl
    cases t with
    | stop a =>
      exact (bounded_lower_stop_scaled obs p f hp Q L hL h (n+1) hn).trans
        (mean_optimal_all _ f a (history_mass_nonneg obs p hp h))
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change h i = none ∧ ∀ a, LegalReadHistory (recordRead h i a) (next a) at hl
      change mass (historyMass obs p h)*L h (n+1) ≤
        ∑ a, treeLoss obs f (restrictMass obs (historyMass obs p h) i a) (next a)
      apply (bounded_lower_read_scaled obs p f hp Q L hL h n hn i hl.1).trans
      apply Finset.sum_le_sum
      intro a _
      rw [← history_mass_child obs p h i a hl.1]
      exact ih _ _ (by omega) (ht a) (hl.2 a)

theorem bounded_history_upper_sound_mass (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (Q : ℕ) (U : HistoryTable I A)
    (hU : BoundedHistoryUpper obs p f Q U) :
    ∀ (n : ℕ) (h : I → Option A) (t : ReadTree I A),
      n ≤ Q → Fits n t → LegalReadHistory h t →
      treeGain obs f (historyMass obs p h) t ≤ mass (historyMass obs p h)*U h n := by
  intro n
  induction n with
  | zero =>
    intro h t hn ht hl
    cases t with
    | stop a => exact bounded_upper_stop_scaled obs p f hp Q U hU h 0 hn
    | read i next => exact False.elim ht
  | succ n ih =>
    intro h t hn ht hl
    cases t with
    | stop a => exact bounded_upper_stop_scaled obs p f hp Q U hU h (n+1) hn
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change h i = none ∧ ∀ a, LegalReadHistory (recordRead h i a) (next a) at hl
      rw [treeGain]
      apply le_trans _ (bounded_upper_read_scaled obs p f hp Q U hU h n hn i hl.1)
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro a _
      rw [← history_mass_child obs p h i a hl.1]
      exact ih _ _ (by omega) (ht a) (hl.2 a)

theorem bounded_lower_root_sound (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : mass p = 1) (Q : ℕ)
    (L : HistoryTable I A) (hL : BoundedHistoryLower obs p f Q L)
    (t : ReadTree I A) (ht : Fits Q t) (hl : LegalReadHistory (fun _ => none) t) :
    L (fun _ => none) Q ≤ treeLoss obs f p t := by
  have he := bounded_history_lower_sound_mass obs p f hp Q L hL Q (fun _ => none) t le_rfl ht hl
  rw [history_mass_empty,hp1,one_mul] at he
  exact he

theorem bounded_upper_root_sound (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : mass p = 1) (Q : ℕ)
    (U : HistoryTable I A) (hU : BoundedHistoryUpper obs p f Q U)
    (t : ReadTree I A) (ht : Fits Q t) (hl : LegalReadHistory (fun _ => none) t) :
    treeGain obs f p t ≤ U (fun _ => none) Q := by
  have he := bounded_history_upper_sound_mass obs p f hp Q U hU Q (fun _ => none) t le_rfl ht hl
  rw [history_mass_empty,hp1,one_mul] at he
  exact he

theorem history_mass_supported (obs : I → X → A) (p : X → ℝ) (h : I → Option A) :
    HistorySupported obs (historyMass obs p h) h := by
  classical
  intro x i a hi hx
  have hh : ∀ j b, h j = some b → obs j x = b := by
    by_contra hn
    exact hx (by simp [historyMass,hn])
  exact hh i a hi

theorem history_continuation_attains (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h : I → Option A) (n : ℕ) :
    ∃ t : ReadTree I A, Fits n t ∧ LegalReadHistory h t ∧
      treeLoss obs f (historyMass obs p h)
        (bayesTree obs f (historyMass obs p h) t) =
          mass (historyMass obs p h)*exactHistoryLower obs p f h n ∧
      treeGain obs f (historyMass obs p h) t =
          mass (historyMass obs p h)*exactHistoryUpper obs p f h n := by
  let q := historyMass obs p h
  have hq := history_mass_nonneg obs p hp h
  obtain ⟨t,ht,hl,he⟩ := legal_policy_reduction obs f n q h (bestTree obs f n q)
    (history_mass_supported obs p h) (bestTree_spec obs f n q hq).1
  have hi := bayesTree_improves obs f n q t hq ht
  have hfit := bayesTree_fits obs f n q t ht
  have hmin := (bestTree_spec obs f n q hq).2 _ hfit
  have he' : treeLoss obs f q (bayesTree obs f q t) = bestRisk obs f q n := by
    exact le_antisymm (hi.trans_eq he) hmin
  have hg := adaptive_gain_identity obs f n q t hq ht
  rw [he'] at hg
  refine ⟨t,ht,hl,?_,?_⟩
  · rw [exact_history_lower_scale obs p f hp]
    exact he'
  · rw [exact_history_upper_scale obs p f hp]
    change treeGain obs f q t = bestGain obs f q n
    unfold bestGain
    linarith

theorem bounded_exact_tables (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (Q : ℕ) :
    BoundedHistoryLower obs p f Q (exactHistoryLower obs p f) ∧
    BoundedHistoryUpper obs p f Q (exactHistoryUpper obs p f) := by
  have hL := (normalized_lower_iff_scaled obs p f hp _).mpr (exact_history_lower_certificate obs p f hp)
  have hU := (normalized_upper_iff_scaled obs p f hp _).mpr (exact_history_upper_certificate obs p f hp)
  exact ⟨⟨fun h n _ hm => (hL h n hm).1,fun h n i _ hm hi => (hL h n hm).2 i hi⟩,
    ⟨fun h n _ hm => (hU h n hm).1,fun h n i _ hm hi => (hU h n hm).2 i hi⟩⟩

end
end Nightfall.GEv6
