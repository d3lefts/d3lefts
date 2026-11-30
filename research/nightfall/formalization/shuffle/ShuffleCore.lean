import Lean
import Std

/-!
Core mathematical bridge for the v2.1 shuffle manuscript.
This file deliberately contains no finite enumeration results or assumed checker receipts.
The numerical forcing theorems require the separate exhaustive checker.
-/

set_option autoImplicit false

namespace Nightfall.Shuffle

def Word (n : Nat) := Fin n → Nat

def InjectiveWord {n : Nat} (x : Word n) : Prop :=
  ∀ i j, x i = x j → i = j

def Comparison (n : Nat) := Fin n → Fin n → Prop

def Realizes {n : Nat} (r : Comparison n) (x : Word n) : Prop :=
  ∀ i j, r i j → x i < x j

inductive Closure {n : Nat} (r : Comparison n) : Fin n → Fin n → Prop where
  | edge {i j : Fin n} : r i j → Closure r i j
  | trans {i j l : Fin n} : Closure r i j → Closure r j l → Closure r i l

theorem closure_sound {n : Nat} {r : Comparison n} {x : Word n}
    (h : Realizes r x) : Realizes (Closure r) x := by
  intro i j hij
  induction hij with
  | edge h₀ => exact h _ _ h₀
  | trans _ _ ih₁ ih₂ => exact Nat.lt_trans ih₁ ih₂

theorem realized_acyclic {n : Nat} {r : Comparison n} {x : Word n}
    (h : Realizes r x) (i : Fin n) : ¬ Closure r i i := by
  intro hi
  have hx := closure_sound h i i hi
  omega

/- The gap lemma gives an integer insertion rank; shifting existing ranks
   avoids any need to choose an irrational or a dense ambient order. -/
theorem finite_gap (lo hi : List Nat)
    (h : ∀ a ∈ lo, ∀ b ∈ hi, a < b) :
    ∃ c : Nat, (∀ a ∈ lo, a < c) ∧ (∀ b ∈ hi, c ≤ b) := by
  induction lo with
  | nil =>
    refine ⟨0, ?_, ?_⟩
    · intro a ha
      simp at ha
    · intro b hb
      omega
  | cons a lo ih =>
    have htail : ∀ u ∈ lo, ∀ v ∈ hi, u < v := by
      intro u hu v hv
      exact h u (List.mem_cons.mpr (Or.inr hu)) v hv
    obtain ⟨c, hc₁, hc₂⟩ := ih htail
    by_cases hac : a < c
    · refine ⟨c, ?_, hc₂⟩
      intro u hu
      rcases List.mem_cons.mp hu with hu | hu
      · subst u
        exact hac
      · exact hc₁ u hu
    · refine ⟨a + 1, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with hu | hu
        · subst u
          omega
        · have hh := hc₁ u hu
          omega
      · intro v hv
        have hh := h a (List.mem_cons.mpr (Or.inl rfl)) v hv
        omega

def shiftRank (c a : Nat) : Nat := if a < c then a else a + 1

theorem shiftRank_lt_iff (c a b : Nat) :
    shiftRank c a < shiftRank c b ↔ a < b := by
  by_cases ha : a < c <;> by_cases hb : b < c <;>
    simp [shiftRank, ha, hb] <;> omega

theorem shiftRank_ne_new (c a : Nat) : shiftRank c a ≠ c := by
  by_cases ha : a < c <;> simp [shiftRank, ha] <;> omega

/-- One insertion step of Lemma 2.2, with old comparisons preserved. -/
theorem rank_insertion (lo hi : List Nat)
    (h : ∀ a ∈ lo, ∀ b ∈ hi, a < b) :
    ∃ c : Nat,
      (∀ a b, shiftRank c a < shiftRank c b ↔ a < b) ∧
      (∀ a, shiftRank c a ≠ c) ∧
      (∀ a ∈ lo, shiftRank c a < c) ∧
      (∀ b ∈ hi, c < shiftRank c b) := by
  obtain ⟨c, h₁, h₂⟩ := finite_gap lo hi h
  refine ⟨c, shiftRank_lt_iff c, shiftRank_ne_new c, ?_, ?_⟩
  · intro a ha
    have hh := h₁ a ha
    simp [shiftRank, hh]
  · intro b hb
    have hh := h₂ b hb
    have hn : ¬ b < c := by omega
    simp [shiftRank, hn]
    omega

/-- A partition of a consecutive interval into increasing position blocks.
    No assumption on the values of the ambient word is hidden here. -/
structure Partition (n k t : Nat) where
  start : Nat
  block : Fin k → Fin t → Fin n
  fits : start + k * t ≤ n
  ordered : ∀ a i j, i.val < j.val → (block a i).val < (block a j).val
  disjoint : ∀ a b i j, block a i = block b j → a = b ∧ i = j
  covers : ∀ q : Fin n,
    (start ≤ q.val ∧ q.val < start + k * t) ↔
      ∃ a i, block a i = q

def CommonPattern {n k t : Nat} (p : Partition n k t) (x : Word n) : Prop :=
  ∀ a b i j, x (p.block a i) < x (p.block a j) ↔
    x (p.block b i) < x (p.block b j)

def ShuffleOfOrder {n : Nat} (k t : Nat) (x : Word n) : Prop :=
  ∃ p : Partition n k t, CommonPattern p x

def HasShuffle {n : Nat} (k : Nat) (x : Word n) : Prop :=
  ∃ t : Nat, 2 ≤ t ∧ ShuffleOfOrder k t x

def ForcedPattern {n k t : Nat} (r : Comparison n)
    (p : Partition n k t) (pat : Fin t → Nat) : Prop :=
  ∀ a i j, pat i < pat j → r (p.block a i) (p.block a j)

theorem forced_pattern_iff {n k t : Nat} {r : Comparison n}
    {p : Partition n k t} {x : Word n} {pat : Fin t → Nat}
    (hi : ∀ i j, pat i = pat j → i = j)
    (hr : Realizes r x) (hf : ForcedPattern r p pat)
    (a : Fin k) (i j : Fin t) :
    x (p.block a i) < x (p.block a j) ↔ pat i < pat j := by
  constructor
  · intro h
    by_cases ht : pat i < pat j
    · exact ht
    · by_cases he : pat i = pat j
      · have hij := hi i j he
        subst j
        omega
      · have hrev : pat j < pat i := by omega
        have hh := hr _ _ (hf a j i hrev)
        omega
  · intro h
    exact hr _ _ (hf a i j h)

/-- Theorem 3.2: forced pattern partitions certify actual shuffles. -/
theorem certificate_sound {n k t : Nat} {r : Comparison n}
    {p : Partition n k t} {x : Word n} {pat : Fin t → Nat}
    (hi : ∀ i j, pat i = pat j → i = j)
    (hr : Realizes r x) (hf : ForcedPattern r p pat) :
    ShuffleOfOrder k t x := by
  refine ⟨p, ?_⟩
  intro a b i j
  exact (forced_pattern_iff hi hr hf a i j).trans
    (forced_pattern_iff hi hr hf b i j).symm

theorem transitive_certificate_sound {n k t : Nat} {r : Comparison n}
    {p : Partition n k t} {x : Word n} {pat : Fin t → Nat}
    (hi : ∀ i j, pat i = pat j → i = j)
    (hr : Realizes r x) (hf : ForcedPattern (Closure r) p pat) :
    ShuffleOfOrder k t x :=
  certificate_sound hi (closure_sound hr) hf

def ClosedRoot {n : Nat} (k : Nat) (r : Comparison n) : Prop :=
  ∃ t : Nat, 2 ≤ t ∧ ∃ p : Partition n k t, ∃ pat : Fin t → Nat,
    (∀ i j, pat i = pat j → i = j) ∧ ForcedPattern (Closure r) p pat

theorem closed_root_sound {n k : Nat} {r : Comparison n} {x : Word n}
    (hc : ClosedRoot k r) (hr : Realizes r x) : HasShuffle k x := by
  obtain ⟨t, ht, p, pat, hi, hf⟩ := hc
  exact ⟨t, ht, transitive_certificate_sound hi hr hf⟩

def Forces (k n : Nat) : Prop :=
  ∀ x : Word n, InjectiveWord x → HasShuffle k x

/-- Corollary 3.3's semantic bridge. Enumeration must separately prove
    coverage of every pair-avoiding word and closure of every retained root. -/
theorem covered_roots_force {n k : Nat} (roots : List (Comparison n))
    (cover : ∀ x : Word n, InjectiveWord x →
      ShuffleOfOrder k 2 x ∨ ∃ r ∈ roots, Realizes r x)
    (closed : ∀ r ∈ roots, ClosedRoot k r) : Forces k n := by
  intro x hx
  rcases cover x hx with hp | ⟨r, hm, hr⟩
  · exact ⟨2, Nat.le_refl 2, hp⟩
  · exact closed_root_sound (closed r hm) hr

/-- Binary refinement is sound because an injective word gives a strict
    total order on distinct positions. -/
def AddComparison {n : Nat} (r : Comparison n) (a b : Fin n) :
    Comparison n := fun i j => r i j ∨ (i = a ∧ j = b)

theorem split_realization {n : Nat} {r : Comparison n} {x : Word n}
    {a b : Fin n} (hne : a ≠ b) (hx : InjectiveWord x) (hr : Realizes r x) :
    Realizes (AddComparison r a b) x ∨ Realizes (AddComparison r b a) x := by
  have hv : x a ≠ x b := fun h => hne (hx a b h)
  by_cases hlt : x a < x b
  · left
    intro i j hij
    rcases hij with hij | ⟨hi, hj⟩
    · exact hr i j hij
    · subst i
      subst j
      exact hlt
  · right
    have hgt : x b < x a := by omega
    intro i j hij
    rcases hij with hij | ⟨hi, hj⟩
    · exact hr i j hij
    · subst i
      subst j
      exact hgt

inductive RefinedCertificate {n : Nat} (k : Nat) : Comparison n → Prop where
  | leaf {r : Comparison n} : ClosedRoot k r → RefinedCertificate k r
  | split {r : Comparison n} {a b : Fin n} :
      a ≠ b → RefinedCertificate k (AddComparison r a b) →
      RefinedCertificate k (AddComparison r b a) → RefinedCertificate k r

theorem refinement_sound {n k : Nat} {r : Comparison n}
    (h : RefinedCertificate k r) (x : Word n) (hx : InjectiveWord x)
    (hr : Realizes r x) : HasShuffle k x := by
  induction h with
  | leaf hc => exact closed_root_sound hc hr
  | split hn _ _ ih₁ ih₂ =>
    rcases split_realization hn hx hr with h₁ | h₂
    · exact ih₁ h₁
    · exact ih₂ h₂

#print axioms closure_sound
#print axioms realized_acyclic
#print axioms rank_insertion
#print axioms certificate_sound
#print axioms transitive_certificate_sound
#print axioms covered_roots_force
#print axioms split_realization
#print axioms refinement_sound

end Nightfall.Shuffle
