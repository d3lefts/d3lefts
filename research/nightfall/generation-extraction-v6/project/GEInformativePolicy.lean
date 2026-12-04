import GEBoundedHistoryCertificate

/-! Close the remaining policy-scope and endpoint clauses of Theorem 12.1.
A deterministic read is constant on the current support. Removing it,
or a repeated read, preserves the loss exactly without increasing depth.
Zero-mass branches can always be replaced by stops. -/
namespace Nightfall.GEv6
open Finset
section
variable {X : Type*} {I A : Type} [Fintype X] [Fintype I] [Fintype A]
  [DecidableEq A] [DecidableEq I]

def InformativeTree (obs : I → X → A) :
    (X → ℝ) → ReadTree I A → Prop
  | _, .stop _ => True
  | p, .read i next =>
    (¬ ∃ a, ∀ x, p x ≠ 0 → obs i x = a) ∧
      ∀ a, InformativeTree obs (restrictMass obs p i a) (next a)

theorem deterministic_restrict (obs : I → X → A) (p : X → ℝ)
    (i : I) (a : A) (ha : ∀ x, p x ≠ 0 → obs i x = a) (b : A) :
    restrictMass obs p i b = if b=a then p else fun _ => 0 := by
  funext x
  by_cases hx : p x = 0
  · by_cases hb : b=a <;> simp [restrictMass,hx,hb]
  · have hr := ha x hx
    by_cases hb : b=a
    · subst b
      simp [restrictMass,hr]
    · simp [restrictMass,hr,hb,Ne.symm hb]

theorem deterministic_read_loss (obs : I → X → A) (f p : X → ℝ)
    (i : I) (a : A) (ha : ∀ x, p x ≠ 0 → obs i x = a)
    (next : A → ReadTree I A) :
    treeLoss obs f p (.read i next) = treeLoss obs f p (next a) := by
  change (∑ b, treeLoss obs f (restrictMass obs p i b) (next b)) = _
  rw [Finset.sum_eq_single a]
  · rw [deterministic_restrict obs p i a ha a,if_pos rfl]
  · intro b _ hb
    rw [deterministic_restrict obs p i a ha b,if_neg hb]
    exact legal_zero_tree_loss obs f _
  · intro hn
    exact False.elim (hn (Finset.mem_univ a))

theorem informative_policy_reduction (obs : I → X → A) (f : X → ℝ) :
    ∀ (n : ℕ) (p : X → ℝ) (h : I → Option A) (t : ReadTree I A),
      HistorySupported obs p h → Fits n t →
      ∃ u : ReadTree I A, Fits n u ∧ LegalReadHistory h u ∧
        InformativeTree obs p u ∧ treeLoss obs f p u = treeLoss obs f p t := by
  classical
  intro n
  induction n with
  | zero =>
    intro p h t hs ht
    cases t with
    | stop a => exact ⟨.stop a,ht,trivial,trivial,rfl⟩
    | read i next => exact False.elim ht
  | succ n ih =>
    intro p h t hs ht
    by_cases hpz : p = fun _ => 0
    · subst p
      exact ⟨.stop 0,trivial,trivial,trivial,
        (legal_zero_tree_loss obs f (.stop 0)).trans (legal_zero_tree_loss obs f t).symm⟩
    cases t with
    | stop a => exact ⟨.stop a,ht,trivial,trivial,rfl⟩
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      by_cases hd : ∃ a, ∀ x, p x ≠ 0 → obs i x = a
      · obtain ⟨a,ha⟩ := hd
        obtain ⟨u,hu,hl,hi,he⟩ := ih p h (next a) hs (ht a)
        exact ⟨u,legal_fits_succ n u hu,hl,hi,
          he.trans (deterministic_read_loss obs f p i a ha next).symm⟩
      · have hh : h i = none := by
          cases he : h i with
          | none => rfl
          | some a => exact False.elim (hd ⟨a,fun x hx => hs x i a he hx⟩)
        have hc : ∀ a : A, ∃ u : ReadTree I A, Fits n u ∧
            LegalReadHistory (recordRead h i a) u ∧
            InformativeTree obs (restrictMass obs p i a) u ∧
            treeLoss obs f (restrictMass obs p i a) u =
              treeLoss obs f (restrictMass obs p i a) (next a) := by
          intro a
          exact ih _ _ _ (legal_restrict_record obs p h hs i a) (ht a)
        choose u hu using hc
        refine ⟨.read i u,?_,?_,?_,?_⟩
        · exact fun a => (hu a).1
        · exact ⟨hh,fun a => (hu a).2.1⟩
        · exact ⟨hd,fun a => (hu a).2.2.1⟩
        · change (∑ a, treeLoss obs f (restrictMass obs p i a) (u a)) =
            ∑ a, treeLoss obs f (restrictMass obs p i a) (next a)
          exact Finset.sum_congr rfl (fun a _ => (hu a).2.2.2)

theorem bounded_lower_all_trees (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : mass p = 1) (Q : ℕ)
    (L : HistoryTable I A) (hL : BoundedHistoryLower obs p f Q L)
    (t : ReadTree I A) (ht : Fits Q t) :
    L (fun _ => none) Q ≤ treeLoss obs f p (bayesTree obs f p t) := by
  have hs : HistorySupported obs p (fun _ => none) := by
    intro x i a ha _
    simp at ha
  obtain ⟨u,hu,hl,_,he⟩ := informative_policy_reduction obs f Q p (fun _ => none)
    (bayesTree obs f p t) hs (bayesTree_fits obs f Q p t ht)
  rw [← he]
  exact bounded_lower_root_sound obs p f hp hp1 Q L hL u hu hl

theorem bounded_upper_all_trees (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : mass p = 1) (Q : ℕ)
    (U : HistoryTable I A) (hU : BoundedHistoryUpper obs p f Q U)
    (t : ReadTree I A) (ht : Fits Q t) :
    treeGain obs f p t ≤ U (fun _ => none) Q := by
  have hs : HistorySupported obs p (fun _ => none) := by
    intro x i a ha _
    simp at ha
  obtain ⟨u,hu,hl,_,he⟩ := informative_policy_reduction obs f Q p (fun _ => none)
    (bayesTree obs f p t) hs (bayesTree_fits obs f Q p t ht)
  have h1 := adaptive_gain_identity obs f Q p t hp ht
  have h2 := adaptive_gain_identity obs f Q p u hp hu
  have hi := bayesTree_improves obs f Q p u hp hu
  rw [he] at hi
  have hle : treeGain obs f p t ≤ treeGain obs f p u := by linarith
  exact hle.trans (bounded_upper_root_sound obs p f hp hp1 Q U hU u hu hl)

theorem informative_optimal_bayes (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (Q : ℕ) :
    ∃ t : ReadTree I A, Fits Q t ∧ LegalReadHistory (fun _ => none) t ∧
      InformativeTree obs p t ∧
      treeLoss obs f p (bayesTree obs f p t) = bestRisk obs f p Q := by
  have hs : HistorySupported obs p (fun _ => none) := by
    intro x i a ha _
    simp at ha
  obtain ⟨t,ht,hl,hi,he⟩ := informative_policy_reduction obs f Q p (fun _ => none)
    (bestTree obs f Q p) hs (bestTree_spec obs f Q p hp).1
  have h1 := bayesTree_improves obs f Q p t hp ht
  have h2 := (bestTree_spec obs f Q p hp).2 _ (bayesTree_fits obs f Q p t ht)
  refine ⟨t,ht,hl,hi,le_antisymm ?_ h2⟩
  exact h1.trans_eq he

theorem endpoint_variance_zero (p f : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : mass p = 1) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hm : mean p f = 0 ∨ mean p f = 1) : varianceMass p f = 0 := by
  unfold varianceMass
  rcases hm with hm | hm
  · have hsum : ∑ x, p x * f x = 0 := by simpa [mean,hp1] using hm
    rw [hm,zero_mean_risk p f hp (fun x => (hf x).1) hsum]
  · have hsum : ∑ x, p x * f x = 1 := by simpa [mean,hp1] using hm
    have hsum' : ∑ x, p x*(1-f x) = 0 := by
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hsum]
      change mass p-1=0
      rw [hp1,sub_self]
    rw [hm,one_mean_risk p f hp (fun x => (hf x).2) hsum']

theorem tree_between_nonnegative (obs : I → X → A) (f : X → ℝ) (m : ℝ) :
    ∀ (n : ℕ) (p : X → ℝ) (t : ReadTree I A),
      (∀ x, 0 ≤ p x) → Fits n t → 0 ≤ treeBetween obs f p m t := by
  intro n
  induction n with
  | zero =>
    intro p t hp ht
    cases t with
    | stop a => exact mul_nonneg (Finset.sum_nonneg fun x _ => hp x) (sq_nonneg _)
    | read i next => exact False.elim ht
  | succ n ih =>
    intro p t hp ht
    cases t with
    | stop a => exact mul_nonneg (Finset.sum_nonneg fun x _ => hp x) (sq_nonneg _)
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change 0 ≤ ∑ a, treeBetween obs f (restrictMass obs p i a) m (next a)
      exact Finset.sum_nonneg fun a _ => ih _ _ (restrict_nonneg obs p i a hp) (ht a)

theorem endpoint_every_bayes_risk_zero (obs : I → X → A) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : mass p = 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : mean p f=0 ∨ mean p f=1)
    (Q : ℕ) (t : ReadTree I A) (ht : Fits Q t) :
    treeLoss obs f p (bayesTree obs f p t) = 0 := by
  have he := tree_between_identity obs f (mean p f) Q p t hp ht
  have hv := endpoint_variance_zero p f hp hp1 hf hm
  change loss p f (mean p f)=0 at hv
  rw [hv] at he
  have h1 := risk_nonnegative obs f Q p (bayesTree obs f p t) hp (bayesTree_fits obs f Q p t ht)
  have h2 := tree_between_nonnegative obs f (mean p f) Q p t hp ht
  linarith

end
end Nightfall.GEv6
