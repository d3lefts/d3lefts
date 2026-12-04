import GETreePearson

/-! Section 12.1: repeated coordinate reads can be removed exactly.
The history is an actual partial assignment of prior observations, not
a restriction on the source law. Impossible branches contribute zero.
The reduction preserves every tree's loss and never increases depth. -/
namespace Nightfall.GEv6
open Finset

section
variable {X : Type*} {I A : Type} [Fintype X] [Fintype I] [Fintype A]
  [DecidableEq A] [DecidableEq I]

def recordRead (h : I → Option A) (i : I) (a : A) : I → Option A :=
  fun j => if j = i then some a else h j

def LegalReadHistory : (I → Option A) → ReadTree I A → Prop
  | _, .stop _ => True
  | h, .read i next => h i = none ∧ ∀ a, LegalReadHistory (recordRead h i a) (next a)

def HistorySupported (obs : I → X → A) (p : X → ℝ) (h : I → Option A) : Prop :=
  ∀ x i a, h i = some a → p x ≠ 0 → obs i x = a

theorem legal_fits_succ : ∀ (n : ℕ) (t : ReadTree I A),
    Fits n t → Fits (n+1) t := by
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t with
    | stop a => trivial
    | read i next => exact False.elim ht
  | succ n ih =>
    intro t ht
    cases t with
    | stop a => trivial
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change ∀ a, Fits (n+1) (next a)
      exact fun a => ih _ (ht a)

theorem legal_zero_tree_loss (obs : I → X → A) (f : X → ℝ) :
    ∀ (t : ReadTree I A), treeLoss obs f (fun _ => 0) t = 0 := by
  intro t
  induction t with
  | stop a => simp [treeLoss, loss]
  | read i next ih =>
    change (∑ a, treeLoss obs f (restrictMass obs (fun _ => 0) i a) (next a)) = 0
    have he (a : A) : restrictMass obs (fun _ => 0) i a = fun _ => 0 := by
      funext x
      simp [restrictMass]
    simp only [he, ih, Finset.sum_const_zero]

theorem legal_restrict_record (obs : I → X → A) (p : X → ℝ)
    (h : I → Option A) (hs : HistorySupported obs p h) (i : I) (a : A) :
    HistorySupported obs (restrictMass obs p i a) (recordRead h i a) := by
  intro x j b hj hx
  have hr : obs i x = a := by
    by_contra hn
    exact hx (by simp [restrictMass, hn])
  have hp : p x ≠ 0 := by simpa [restrictMass, hr] using hx
  by_cases he : j = i
  · subst j
    have hab : a = b := by simpa [recordRead] using hj
    exact hr.trans hab
  · exact hs x j b (by simpa [recordRead, he] using hj) hp

theorem legal_restrict_known (obs : I → X → A) (p : X → ℝ)
    (h : I → Option A) (hs : HistorySupported obs p h) (i : I) (a : A)
    (ha : h i = some a) (b : A) :
    restrictMass obs p i b = if b = a then p else fun _ => 0 := by
  funext x
  by_cases hx : p x = 0
  · by_cases hb : b = a <;> simp [restrictMass, hx, hb]
  · have hr := hs x i a ha hx
    by_cases hb : b = a
    · subst b
      simp [restrictMass, hr]
    · have hba : a ≠ b := Ne.symm hb
      simp [restrictMass, hr, hb, hba]

theorem legal_repeat_loss (obs : I → X → A) (f : X → ℝ)
    (p : X → ℝ) (h : I → Option A) (hs : HistorySupported obs p h)
    (i : I) (a : A) (ha : h i = some a) (next : A → ReadTree I A) :
    treeLoss obs f p (.read i next) = treeLoss obs f p (next a) := by
  change (∑ b, treeLoss obs f (restrictMass obs p i b) (next b)) = _
  rw [Finset.sum_eq_single a]
  · rw [legal_restrict_known obs p h hs i a ha a, if_pos rfl]
  · intro b _ hb
    rw [legal_restrict_known obs p h hs i a ha b, if_neg hb]
    exact legal_zero_tree_loss obs f _
  · intro hn
    exact False.elim (hn (Finset.mem_univ a))

/-- Exact loss-preserving conversion for every policy, not merely
for an optimal policy. The starting history may be arbitrary. -/
theorem legal_policy_reduction (obs : I → X → A) (f : X → ℝ) :
    ∀ (n : ℕ) (p : X → ℝ) (h : I → Option A) (t : ReadTree I A),
      HistorySupported obs p h → Fits n t →
      ∃ u : ReadTree I A, Fits n u ∧ LegalReadHistory h u ∧
        treeLoss obs f p u = treeLoss obs f p t := by
  classical
  intro n
  induction n with
  | zero =>
    intro p h t hs ht
    cases t with
    | stop a => exact ⟨.stop a, ht, trivial, rfl⟩
    | read i next => exact False.elim ht
  | succ n ih =>
    intro p h t hs ht
    cases t with
    | stop a => exact ⟨.stop a, ht, trivial, rfl⟩
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      cases hh : h i with
      | some a =>
        obtain ⟨u, hu, hl, he⟩ := ih p h (next a) hs (ht a)
        exact ⟨u, legal_fits_succ n u hu, hl,
          he.trans (legal_repeat_loss obs f p h hs i a hh next).symm⟩
      | none =>
        have hc : ∀ a : A, ∃ u : ReadTree I A, Fits n u ∧
            LegalReadHistory (recordRead h i a) u ∧
            treeLoss obs f (restrictMass obs p i a) u =
              treeLoss obs f (restrictMass obs p i a) (next a) := by
          intro a
          exact ih _ _ _ (legal_restrict_record obs p h hs i a) (ht a)
        choose u hu using hc
        refine ⟨.read i u, ?_, ?_, ?_⟩
        · exact fun a => (hu a).1
        · exact ⟨hh, fun a => (hu a).2.1⟩
        · change (∑ a, treeLoss obs f (restrictMass obs p i a) (u a)) =
            ∑ a, treeLoss obs f (restrictMass obs p i a) (next a)
          exact Finset.sum_congr rfl (fun a _ => (hu a).2.2)

/-- The unrestricted Bellman minimum is exactly attained in the
manuscript's no-repeat class at the same read budget. -/
theorem legal_optimal_risk (obs : I → X → A) (f : X → ℝ)
    (n : ℕ) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    ∃ u : ReadTree I A, Fits n u ∧ LegalReadHistory (fun _ => none) u ∧
      treeLoss obs f p u = bestRisk obs f p n ∧
      ∀ t : ReadTree I A, Fits n t → LegalReadHistory (fun _ => none) t →
        treeLoss obs f p u ≤ treeLoss obs f p t := by
  have hs : HistorySupported obs p (fun _ => none) := by
    intro x i a ha _
    simp at ha
  obtain ⟨u, hu, hl, he⟩ := legal_policy_reduction obs f n p
    (fun _ => none) (bestTree obs f n p) hs (bestTree_spec obs f n p hp).1
  refine ⟨u, hu, hl, he, ?_⟩
  intro t ht _
  rw [he]
  exact (bestTree_spec obs f n p hp).2 t ht

end
end Nightfall.GEv6
