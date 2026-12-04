import Mathlib
import T2UniformParseval

/-! The parity-query geometry of Section 10.2.
A representation of length at most 2t splits into two t-query paths.
Padding by the zero label preserves its phase. A diagonal phase query
on a two-branch control register followed by the Hadamard measurement
recovers their relative sign with probability one. -/
namespace Nightfall.GEv6.ParityPath
open Finset
open Nightfall.StructuralInformation.T2UniformParseval
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def WordBall (R : Finset G) (q : ℕ) (u : G) : Prop :=
  ∃ l : List G, l.length ≤ q ∧ (∀ x ∈ l, x ∈ R) ∧ l.sum = u

theorem word_ball_mono (R : Finset G) (m n : ℕ) (h : m ≤ n) (u : G) :
    WordBall R m u → WordBall R n u := by
  rintro ⟨l,hl,hr,hs⟩
  exact ⟨l,hl.trans h,hr,hs⟩

theorem word_ball_split (R : Finset G) (m n : ℕ) (u : G) :
    WordBall R (m+n) u ↔ ∃ a b : G,
      WordBall R m a ∧ WordBall R n b ∧ a+b=u := by
  constructor
  · rintro ⟨l,hl,hr,hs⟩
    let a := l.take m
    let b := l.drop m
    have hab : a++b = l := List.take_append_drop m l
    have ha : a.length ≤ m := by simp [a]
    have hb : b.length ≤ n := by simp [b]; omega
    have hra : ∀ x ∈ a, x ∈ R := by
      intro x hx
      apply hr x
      rw [← hab]
      exact List.mem_append.mpr (Or.inl hx)
    have hrb : ∀ x ∈ b, x ∈ R := by
      intro x hx
      apply hr x
      rw [← hab]
      exact List.mem_append.mpr (Or.inr hx)
    refine ⟨a.sum,b.sum,⟨a,ha,hra,rfl⟩,⟨b,hb,hrb,rfl⟩,?_⟩
    rw [← List.sum_append,hab,hs]
  · rintro ⟨a,b,⟨l,hl,hR,ha⟩,⟨r,hr,hR',hb⟩,hu⟩
    refine ⟨l++r,?_,?_,?_⟩
    · simp only [List.length_append]; omega
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hR x h
      · exact hR' x h
    · rw [List.sum_append,ha,hb,hu]

theorem word_ball_exact_padding (R : Finset G) (h0 : 0 ∈ R) (q : ℕ) (u : G) :
    WordBall R q u ↔
      ∃ l : List G, l.length = q ∧ (∀ x ∈ l, x ∈ R) ∧ l.sum = u := by
  constructor
  · rintro ⟨l,hl,hR,hs⟩
    refine ⟨l++List.replicate (q-l.length) 0,?_,?_,?_⟩
    · simp; omega
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hR x h
      · have he : x = 0 := (List.mem_replicate.mp h).2
        simpa [he] using h0
    · simp [List.sum_append,hs]
  · rintro ⟨l,hl,hR,hs⟩
    exact ⟨l,hl.le,hR,hs⟩

noncomputable def parityLength (R : Finset G) (u : G)
    (h : ∃ q, WordBall R q u) : ℕ := by
  classical
  exact Nat.find h

theorem parity_length_iff (R : Finset G) (u : G)
    (h : ∃ q, WordBall R q u) (q : ℕ) :
    WordBall R q u ↔ parityLength R u h ≤ q := by
  classical
  constructor
  · exact fun hq => Nat.find_min' h hq
  · intro hq
    exact word_ball_mono R _ q hq u (Nat.find_spec h)

theorem parity_two_path_budget (R : Finset G) (u : G)
    (h : ∃ q, WordBall R q u) (t : ℕ) :
    (∃ a b : G, WordBall R t a ∧ WordBall R t b ∧ a+b=u) ↔
      (parityLength R u h + 1)/2 ≤ t := by
  rw [← word_ball_split,parity_length_iff R u h]
  omega

/-- The product of actual oracle signs along a word. -/
noncomputable def wordPhase (s : AddChar G ℂ) (l : List G) : ℝ :=
  (l.map (sign s)).prod

theorem word_phase_sum (h₂ : ∀ x : G, x+x=0) (s : AddChar G ℂ) (l : List G) :
    wordPhase s l = sign s l.sum := by
  induction l with
  | nil => simp [wordPhase,sign]
  | cons a l ih =>
    change sign s a * wordPhase s l = sign s (a+l.sum)
    rw [ih,sign_mul h₂]

theorem phase_sign_cases (h₂ : ∀ x : G, x+x=0) (s : AddChar G ℂ) (x : G) :
    sign s x = 1 ∨ sign s x = -1 := by
  rcases char_sign h₂ s x with h | h
  · left; simp [sign,h]
  · right; simp [sign,h]

/-- A phase query controlled by the two branch labels. Amplitudes here
are in units of 1/sqrt(2), so initial state (1,1) has norm one. -/
noncomputable def twoPathStep (s : AddChar G ℂ) (a b : G) (z : ℝ × ℝ) : ℝ × ℝ :=
  (sign s a*z.1,sign s b*z.2)

noncomputable def twoPathRun (s : AddChar G ℂ) : List (G × G) → ℝ × ℝ
  | [] => (1,1)
  | p::ps => twoPathStep s p.1 p.2 (twoPathRun s ps)

noncomputable def controlEnergy (z : ℝ × ℝ) : ℝ :=
  (z.1^2+z.2^2)/2

theorem two_path_step_isometry (h₂ : ∀ x : G, x+x=0)
    (s : AddChar G ℂ) (a b : G) (z : ℝ × ℝ) :
    controlEnergy (twoPathStep s a b z) = controlEnergy z := by
  rcases phase_sign_cases h₂ s a with ha | ha <;>
    rcases phase_sign_cases h₂ s b with hb | hb <;>
    simp [controlEnergy,twoPathStep,ha,hb]

theorem two_path_run_energy (h₂ : ∀ x : G, x+x=0)
    (s : AddChar G ℂ) (l : List (G × G)) :
    controlEnergy (twoPathRun s l) = 1 := by
  induction l with
  | nil => norm_num [twoPathRun,controlEnergy]
  | cons p l ih => rw [twoPathRun,two_path_step_isometry h₂,ih]

theorem two_path_run_phases (h₂ : ∀ x : G, x+x=0)
    (s : AddChar G ℂ) (l : List (G × G)) :
    twoPathRun s l =
      (sign s (l.map Prod.fst).sum,sign s (l.map Prod.snd).sum) := by
  induction l with
  | nil => simp [twoPathRun,sign]
  | cons p l ih =>
    rw [twoPathRun,ih]
    simp [twoPathStep,sign_mul h₂]

/-- Exact Born probabilities after the Hadamard on the normalized
control state. These are the two amplitudes squared in real units. -/
noncomputable def hadamardProb (z : ℝ × ℝ) (positive : Bool) : ℝ :=
  if positive then (z.1+z.2)^2/4 else (z.1-z.2)^2/4

theorem hadamard_prob_total (z : ℝ × ℝ) :
    hadamardProb z true + hadamardProb z false = controlEnergy z := by
  simp [hadamardProb,controlEnergy]
  ring

theorem two_path_exact_parity (h₂ : ∀ x : G, x+x=0)
    (s : AddChar G ℂ) (l : List (G × G)) (u : G)
    (hu : (l.map Prod.fst).sum+(l.map Prod.snd).sum=u) :
    hadamardProb (twoPathRun s l) (decide (sign s u = 1)) = 1 := by
  rw [two_path_run_phases h₂]
  have hprod := sign_mul h₂ s (l.map Prod.fst).sum (l.map Prod.snd).sum
  rw [hu] at hprod
  rcases phase_sign_cases h₂ s (l.map Prod.fst).sum with ha | ha <;>
    rcases phase_sign_cases h₂ s (l.map Prod.snd).sum with hb | hb <;>
    rw [ha,hb] at hprod <;> rw [← hprod] <;>
    norm_num [hadamardProb,ha,hb]

theorem padded_paths_exist (R : Finset G) (h0 : 0 ∈ R) (t : ℕ) (u : G)
    (hu : WordBall R (t+t) u) :
    ∃ l : List (G × G), l.length = t ∧
      (∀ p ∈ l, p.1 ∈ R ∧ p.2 ∈ R) ∧
      (l.map Prod.fst).sum+(l.map Prod.snd).sum=u := by
  obtain ⟨a,b,ha,hb,hab⟩ := (word_ball_split R t t u).mp hu
  obtain ⟨l,hl,hR,hs⟩ := (word_ball_exact_padding R h0 t a).mp ha
  obtain ⟨r,hr,hR',hs'⟩ := (word_ball_exact_padding R h0 t b).mp hb
  have hlen : l.length = r.length := hl.trans hr.symm
  have hzip : ∀ (l r : List G), l.length = r.length →
      (l.zip r).map Prod.fst = l ∧ (l.zip r).map Prod.snd = r ∧
      (∀ p ∈ l.zip r, p.1 ∈ l ∧ p.2 ∈ r) := by
    intro l
    induction l with
    | nil =>
      intro r h
      cases r with
      | nil => simp
      | cons b r => simp at h
    | cons a l ih =>
      intro r h
      cases r with
      | nil => simp at h
      | cons b r =>
        have he : l.length = r.length := by simpa using h
        obtain ⟨h1,h2,h3⟩ := ih r he
        refine ⟨by simp [h1],by simp [h2],?_⟩
        intro p hp
        change p ∈ (a,b) :: l.zip r at hp
        rcases List.mem_cons.mp hp with hp | hp
        · subst p; simp
        · obtain ⟨ha,hb⟩ := h3 p hp
          exact ⟨List.mem_cons.mpr (Or.inr ha),List.mem_cons.mpr (Or.inr hb)⟩
  obtain ⟨h1,h2,h3⟩ := hzip l r hlen
  refine ⟨l.zip r,?_,?_,?_⟩
  · have h := congrArg List.length h1
    simpa [hl] using h
  · intro p hp
    exact ⟨hR _ (h3 p hp).1,hR' _ (h3 p hp).2⟩
  · rw [h1,h2,hs,hs',hab]

theorem parity_exact_upper (h₂ : ∀ x : G, x+x=0)
    (R : Finset G) (h0 : 0 ∈ R) (u : G) (h : ∃ q, WordBall R q u) :
    ∃ l : List (G × G), l.length = (parityLength R u h+1)/2 ∧
      (∀ p ∈ l, p.1 ∈ R ∧ p.2 ∈ R) ∧
      ∀ s : AddChar G ℂ,
        hadamardProb (twoPathRun s l) (decide (sign s u = 1)) = 1 := by
  let t := (parityLength R u h+1)/2
  have hq : parityLength R u h ≤ t+t := by dsimp [t]; omega
  obtain ⟨l,hl,hR,hu⟩ := padded_paths_exist R h0 t u
    ((parity_length_iff R u h _).mpr hq)
  exact ⟨l,hl,hR,fun s => two_path_exact_parity h₂ s l u hu⟩

end Nightfall.GEv6.ParityPath
