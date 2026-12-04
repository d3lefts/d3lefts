import GEConditionalCertificates

/-! Exact positive-history certificate predicates from Theorem 12.1.
The implication back to the mass-scaled predicates handles every
zero-mass history explicitly; this is needed for arbitrary certificates,
not just the particular attaining tables. -/
namespace Nightfall.GEv6
open Finset
section
variable {X : Type*} {I A : Type} [Fintype X] [Fintype I] [Fintype A]
  [DecidableEq A] [DecidableEq I]

def NormalizedHistoryLower (obs : I → X → A) (p f : X → ℝ)
    (L : HistoryTable I A) : Prop :=
  ∀ h n, 0 < mass (historyMass obs p h) →
    L h n ≤ varianceMass (normalizedBelief (historyMass obs p h)) f ∧
    ∀ i, h i = none →
      L h (n+1) ≤ ∑ a, conditionalHistoryProb obs p h i a * L (recordRead h i a) n

def NormalizedHistoryUpper (obs : I → X → A) (p f : X → ℝ)
    (U : HistoryTable I A) : Prop :=
  ∀ h n, 0 < mass (historyMass obs p h) →
    0 ≤ U h n ∧ ∀ i, h i = none →
      conditionalHistoryGain obs p f h i +
        (∑ a, conditionalHistoryProb obs p h i a * U (recordRead h i a) n) ≤ U h (n+1)

theorem history_zero_variance (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h : I → Option A)
    (hz : mass (historyMass obs p h) = 0) :
    varianceMass (historyMass obs p h) f = 0 := by
  have he := zero_mass_atoms _ (history_mass_nonneg obs p hp h) hz
  simp [varianceMass,loss,he]

theorem history_zero_child_mass (obs : I → X → A) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h : I → Option A)
    (hz : mass (historyMass obs p h) = 0) (i : I) (a : A) (hi : h i = none) :
    mass (historyMass obs p (recordRead h i a)) = 0 := by
  have he := zero_mass_atoms _ (history_mass_nonneg obs p hp h) hz
  rw [history_mass_child obs p h i a hi]
  simp [mass,restrictMass,he]

theorem history_zero_read_gain (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h : I → Option A)
    (hz : mass (historyMass obs p h) = 0) (i : I) (hi : h i = none) :
    readGain obs (historyMass obs p h) f i = 0 := by
  unfold readGain
  apply Finset.sum_eq_zero
  intro a _
  have he := history_zero_child_mass obs p hp h hz i a hi
  rw [history_mass_child obs p h i a hi] at he
  rw [he,zero_mul]

theorem normalized_lower_iff_scaled (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (L : HistoryTable I A) :
    NormalizedHistoryLower obs p f L ↔ HistoryLowerCertificate obs p f L := by
  constructor
  · intro hL
    constructor
    · intro h n
      have hm : 0 ≤ mass (historyMass obs p h) :=
        Finset.sum_nonneg fun x _ => history_mass_nonneg obs p hp h x
      rcases hm.eq_or_lt with hz | hpos
      · have hz' := hz.symm
        rw [hz',zero_mul,history_zero_variance obs p f hp h hz']
      · have hv := (hL h n hpos).1
        rw [normalized_belief_variance _ _ hpos.ne'] at hv
        simpa [mul_comm] using (le_div_iff₀ hpos).mp hv
    · intro h n i hi
      have hm : 0 ≤ mass (historyMass obs p h) :=
        Finset.sum_nonneg fun x _ => history_mass_nonneg obs p hp h x
      rcases hm.eq_or_lt with hz | hpos
      · have hz' := hz.symm
        rw [hz',zero_mul]
        simp only [history_zero_child_mass obs p hp h hz' i _ hi, zero_mul, Finset.sum_const_zero, le_refl]
      · have hv := (hL h n hpos).2 i hi
        rw [history_weighted_table_normalization] at hv
        simpa [mul_comm] using (le_div_iff₀ hpos).mp hv
  · intro hL h n hm
    exact lower_certificate_conditional obs p f L hL h n hm

theorem normalized_upper_iff_scaled (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (U : HistoryTable I A) :
    NormalizedHistoryUpper obs p f U ↔ HistoryUpperCertificate obs p f U := by
  constructor
  · intro hU
    constructor
    · intro h n
      have hm : 0 ≤ mass (historyMass obs p h) :=
        Finset.sum_nonneg fun x _ => history_mass_nonneg obs p hp h x
      rcases hm.eq_or_lt with hz | hpos
      · rw [← hz,zero_mul]
      · exact mul_nonneg hpos.le (hU h n hpos).1
    · intro h n i hi
      have hm : 0 ≤ mass (historyMass obs p h) :=
        Finset.sum_nonneg fun x _ => history_mass_nonneg obs p hp h x
      rcases hm.eq_or_lt with hz | hpos
      · have hz' := hz.symm
        rw [history_zero_read_gain obs p f hp h hz' i hi]
        simp only [history_zero_child_mass obs p hp h hz' i _ hi,zero_mul,
          Finset.sum_const_zero,add_zero]
        rw [hz',zero_mul]
      · have hv := (hU h n hpos).2 i hi
        rw [history_gain_normalization obs p f h i hi,
          history_weighted_table_normalization,← add_div] at hv
        simpa [mul_comm] using (div_le_iff₀ hpos).mp hv
  · intro hU h n hm
    exact upper_certificate_conditional obs p f U hU h n hm

theorem normalized_history_lower_sound (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : mass p = 1)
    (L : HistoryTable I A) (hL : NormalizedHistoryLower obs p f L)
    (n : ℕ) (t : ReadTree I A) (ht : Fits n t)
    (hl : LegalReadHistory (fun _ => none) t) :
    L (fun _ => none) n ≤ treeLoss obs f p t := by
  have he := history_lower_sound obs p f L
    ((normalized_lower_iff_scaled obs p f hp L).mp hL) hp n (fun _ => none) t ht hl
  rw [history_mass_empty, hp1, one_mul] at he
  exact he

theorem normalized_history_upper_sound (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : mass p = 1)
    (U : HistoryTable I A) (hU : NormalizedHistoryUpper obs p f U)
    (n : ℕ) (t : ReadTree I A) (ht : Fits n t)
    (hl : LegalReadHistory (fun _ => none) t) :
    treeGain obs f p t ≤ U (fun _ => none) n := by
  have he := history_upper_sound obs p f U
    ((normalized_upper_iff_scaled obs p f hp U).mp hU) n (fun _ => none) t ht hl
  rw [history_mass_empty,hp1,one_mul] at he
  exact he

/-- Interior case of Theorem 12.1: exact risk, maximum between-leaf
variance, maximum literal joint Pearson information, and both attaining
conditional certificate tables, on a single legal deterministic tree. -/
theorem manuscript_bellman_interior (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : mass p = 1)
    (h0 : 0 < mean p f) (h1 : mean p f < 1) (n : ℕ) :
    ∃ (t : ReadTree I A) (L U : HistoryTable I A),
      Fits n t ∧ LegalReadHistory (fun _ => none) t ∧
      treeLoss obs f p (bayesTree obs f p t) = bestRisk obs f p n ∧
      bestRisk obs f p n = varianceMass p f - treeBetween obs f p (mean p f) t ∧
      bestRisk obs f p n = varianceMass p f -
        mean p f*(1-mean p f)*treeJointPearson obs f p (mean p f) t ∧
      (∀ u : ReadTree I A, Fits n u →
        treeBetween obs f p (mean p f) u ≤ treeBetween obs f p (mean p f) t) ∧
      (∀ u : ReadTree I A, Fits n u →
        treeJointPearson obs f p (mean p f) u ≤ treeJointPearson obs f p (mean p f) t) ∧
      NormalizedHistoryLower obs p f L ∧ NormalizedHistoryUpper obs p f U ∧
      L (fun _ => none) n = bestRisk obs f p n ∧
      U (fun _ => none) n = treeGain obs f p t := by
  obtain ⟨t,ht,hl,hr,hχ,hmax⟩ := legal_optimal_joint_pearson obs f n p hp h0 h1
  obtain ⟨hL,hU,hLe,hUe⟩ := history_tables_attain obs p f hp hp1 n
  have hb := tree_between_identity obs f (mean p f) n p t hp ht
  rw [hr] at hb
  have hv : bestRisk obs f p n = varianceMass p f - treeBetween obs f p (mean p f) t := by
    unfold varianceMass
    linarith
  have hg := adaptive_gain_identity obs f n p t hp ht
  rw [hr] at hg
  have hge : bestGain obs f p n = treeGain obs f p t := by
    unfold bestGain
    linarith
  refine ⟨t,exactHistoryLower obs p f,exactHistoryUpper obs p f,ht,hl,hr,hv,hχ,?_,
    hmax,(normalized_lower_iff_scaled obs p f hp _).mpr hL,
    (normalized_upper_iff_scaled obs p f hp _).mpr hU,hLe,hUe.trans hge⟩
  intro u hu
  have hb' := tree_between_identity obs f (mean p f) n p u hp hu
  have hmin : bestRisk obs f p n ≤ treeLoss obs f p (bayesTree obs f p u) :=
    (bestTree_spec obs f n p hp).2 _ (bayesTree_fits obs f n p u hu)
  linarith

end
end Nightfall.GEv6
