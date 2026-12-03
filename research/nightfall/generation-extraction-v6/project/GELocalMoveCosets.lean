import Mathlib

/-! Generation and Extraction v6, Section 8 (linear-code support graph core).

For a binary linear code `C ≤ F₂ⁿ` and `k`, join two codewords when they differ in at
most `k` coordinates.  Reachability in this graph is exactly membership of the
difference in `V_k`, the span of the codewords of weight at most `k`.  Hence the
connected components are the cosets `x + V_k`, every component is a translate of
`V_k` and so has `|V_k|` elements.  Exact finite statements; no entropy, quantum or
query claim is made in this module. -/

namespace Nightfall.GEv6.LocalMove

open Finset

/-- Binary words of length `n`. -/
abbrev Word (n : ℕ) := Fin n → ZMod 2

variable {n : ℕ}

/-- Hamming weight. -/
def wt (x : Word n) : ℕ := (univ.filter (fun i => x i ≠ 0)).card

/-- Number of coordinates on which two words differ. -/
def diffCount (x y : Word n) : ℕ := (univ.filter (fun i => x i ≠ y i)).card

theorem diffCount_eq_wt_sub (x y : Word n) : diffCount x y = wt (y - x) := by
  unfold diffCount wt
  refine congrArg Finset.card (Finset.filter_congr (fun i _ => ?_))
  rw [Pi.sub_apply, ne_eq, ne_eq, sub_eq_zero]
  exact not_congr eq_comm

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

variable (C : Submodule (ZMod 2) (Word n)) (k : ℕ)

/-- Codewords of weight at most `k`. -/
def lowWords : Set (Word n) := {g | g ∈ C ∧ wt g ≤ k}

/-- `V_k`: the span of the codewords of weight at most `k`. -/
def lowSpan : Submodule (ZMod 2) (Word n) := Submodule.span (ZMod 2) (lowWords C k)

theorem lowSpan_le : lowSpan C k ≤ C :=
  Submodule.span_le.mpr (fun _ hg => hg.1)

/-- One local move: both ends are codewords that differ in at most `k` coordinates. -/
def Move (x y : Word n) : Prop := x ∈ C ∧ y ∈ C ∧ diffCount x y ≤ k

/-- Displacements that can be realized by local moves from every codeword. -/
abbrev Good (v : Word n) : Prop :=
  v ∈ C ∧ ∀ x ∈ C, Relation.ReflTransGen (Move C k) x (x + v)

variable {C k}

theorem good_zero : Good C k 0 := by
  refine ⟨C.zero_mem, fun x _ => ?_⟩
  simpa only [add_zero] using
    (Relation.ReflTransGen.refl : Relation.ReflTransGen (Move C k) x x)

theorem good_add {a b : Word n} (ha : Good C k a) (hb : Good C k b) : Good C k (a + b) := by
  refine ⟨C.add_mem ha.1 hb.1, fun x hx => ?_⟩
  have h1 := ha.2 x hx
  have h2 := hb.2 (x + a) (C.add_mem hx ha.1)
  rw [← add_assoc]
  exact h1.trans h2

theorem good_smul (c : ZMod 2) {v : Word n} (hv : Good C k v) : Good C k (c • v) := by
  rcases zmod2_cases c with rfl | rfl
  · rw [zero_smul]
    exact good_zero
  · rw [one_smul]
    exact hv

variable (C k)

/-- The submodule of displacements realizable from every codeword. -/
def reachSub : Submodule (ZMod 2) (Word n) where
  carrier := {v | Good C k v}
  zero_mem' := good_zero
  add_mem' := fun ha hb => good_add ha hb
  smul_mem' := by
    intro c v hv
    exact good_smul c hv

variable {C k}

theorem low_good {g : Word n} (hg : g ∈ lowWords C k) : Good C k g := by
  have hgC : g ∈ C := hg.1
  have hgw : wt g ≤ k := hg.2
  refine ⟨hgC, fun x hx => Relation.ReflTransGen.single ?_⟩
  have e : x + g - x = g := by abel
  have hd : diffCount x (x + g) ≤ k := by
    rw [diffCount_eq_wt_sub, e]
    exact hgw
  exact And.intro hx (And.intro (C.add_mem hx hgC) hd)

theorem lowSpan_le_reachSub : lowSpan C k ≤ reachSub C k :=
  Submodule.span_le.mpr (fun _ hg => low_good hg)

/-- A path of local moves from a codeword stays inside the code. -/
theorem reach_mem {x y : Word n} (hx : x ∈ C)
    (h : Relation.ReflTransGen (Move C k) x y) : y ∈ C := by
  induction h with
  | refl => exact hx
  | tail _ hbc _ => exact hbc.2.1

/-- Every path of local moves changes the word by an element of `V_k`. -/
theorem reach_sub_mem {x y : Word n}
    (h : Relation.ReflTransGen (Move C k) x y) : y - x ∈ lowSpan C k := by
  induction h with
  | refl => simp
  | @tail b c _ hbc ih =>
    have hb : b ∈ C := hbc.1
    have hc : c ∈ C := hbc.2.1
    have hd : diffCount b c ≤ k := hbc.2.2
    have hstep : c - b ∈ lowSpan C k := by
      apply Submodule.subset_span
      have hw : wt (c - b) ≤ k := by
        rw [← diffCount_eq_wt_sub]
        exact hd
      exact And.intro (C.sub_mem hc hb) hw
    have e : c - x = (c - b) + (b - x) := by abel
    rw [e]
    exact (lowSpan C k).add_mem hstep ih

/-- **Local-move reachability.** From a codeword `x`, the word `y` is reachable by moves
inside `C` that each change at most `k` coordinates iff `y - x ∈ V_k`. -/
theorem reach_iff {x y : Word n} (hx : x ∈ C) :
    Relation.ReflTransGen (Move C k) x y ↔ y - x ∈ lowSpan C k := by
  constructor
  · exact reach_sub_mem
  · intro h
    have hg : Good C k (y - x) := lowSpan_le_reachSub h
    have hr := hg.2 x hx
    have e : x + (y - x) = y := by abel
    rw [e] at hr
    exact hr

/-- **Components are cosets of `V_k`.** -/
theorem component_eq_coset {x : Word n} (hx : x ∈ C) :
    {y | Relation.ReflTransGen (Move C k) x y} = {y | y - x ∈ lowSpan C k} := by
  ext y
  exact reach_iff hx

/-- Each component is the translate `x + V_k`. -/
theorem component_eq_translate {x : Word n} (hx : x ∈ C) :
    {y | Relation.ReflTransGen (Move C k) x y} =
      (fun v => x + v) '' (lowSpan C k : Set (Word n)) := by
  rw [component_eq_coset hx]
  ext y
  constructor
  · intro hy
    refine ⟨y - x, hy, ?_⟩
    show x + (y - x) = y
    abel
  · rintro ⟨v, hv, rfl⟩
    have e : x + v - x = v := by abel
    show x + v - x ∈ lowSpan C k
    rw [e]
    exact hv

/-- Reachability is symmetric, so the local-move closure is an equivalence on `C`. -/
theorem reach_symm {x y : Word n} (hx : x ∈ C)
    (h : Relation.ReflTransGen (Move C k) x y) :
    Relation.ReflTransGen (Move C k) y x := by
  have hy : y ∈ C := reach_mem hx h
  rw [reach_iff hy]
  have h' := reach_sub_mem h
  have e : x - y = -(y - x) := by abel
  rw [e]
  exact (lowSpan C k).neg_mem h'

open Classical in
/-- **Equal component sizes.** Every component has exactly `|V_k|` elements. -/
theorem component_card (x : Word n) :
    (univ.filter (fun y => y - x ∈ lowSpan C k)).card =
      (univ.filter (fun v : Word n => v ∈ lowSpan C k)).card := by
  refine Finset.card_bij (fun y _ => y - x) ?_ ?_ ?_
  · intro y hy
    simpa using hy
  · intro y₁ _ y₂ _ h
    exact sub_left_injective h
  · intro v hv
    refine ⟨x + v, ?_, ?_⟩
    · have e : x + v - x = v := by abel
      simpa [e] using hv
    · show x + v - x = v
      abel


/-- **Same component iff same coset label.** -/
theorem same_label_iff_reach {x y : Word n} (hx : x ∈ C) :
    (Submodule.Quotient.mk y : Word n ⧸ lowSpan C k) = Submodule.Quotient.mk x ↔
      Relation.ReflTransGen (Move C k) x y := by
  rw [Submodule.Quotient.eq, reach_iff hx]

open Real

/-- Entropy (nats) of a deterministic label of a uniform point of a finite set whose
nonempty label classes all have the same size `m`: it is `log (|S| / m)`. -/
theorem uniform_label_entropy {α κ : Type*} [DecidableEq κ] (S : Finset α) (f : α → κ)
    (m : ℕ) (hm : 0 < m) (hS : S.Nonempty)
    (hfib : ∀ x ∈ S, (S.filter (fun y => f y = f x)).card = m) :
    ∑ c ∈ S.image f, negMulLog (((S.filter (fun y => f y = c)).card : ℝ) / S.card) =
      log ((S.card : ℝ) / m) := by
  have hconst : ∀ c ∈ S.image f, (S.filter (fun y => f y = c)).card = m := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact hfib x hx
  have hcount : S.card = (S.image f).card * m := by
    rw [Finset.card_eq_sum_card_image f S, Finset.sum_congr rfl hconst, Finset.sum_const,
      smul_eq_mul]
  have hterm : ∀ c ∈ S.image f,
      negMulLog (((S.filter (fun y => f y = c)).card : ℝ) / S.card) =
        negMulLog ((m : ℝ) / S.card) := by
    intro c hc
    rw [hconst c hc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcountR : (S.card : ℝ) = ((S.image f).card : ℝ) * m := by exact_mod_cast hcount
  have hratio : ((S.image f).card : ℝ) * m / S.card = 1 := by
    rw [← hcountR]
    exact div_self hN.ne'
  simp only [negMulLog]
  rw [Real.log_div hm'.ne' hN.ne', Real.log_div hN.ne' hm'.ne']
  have key : ((S.image f).card : ℝ) * (-((m : ℝ) / S.card) * (log m - log S.card)) =
      -(((S.image f).card : ℝ) * m / S.card) * (log m - log S.card) := by ring
  rw [key, hratio]
  ring

open Classical in
/-- The codewords of `C`, as a finite set of words. -/
noncomputable def codeSet (C : Submodule (ZMod 2) (Word n)) : Finset (Word n) :=
  univ.filter (fun y => y ∈ C)

/-- The component label of a codeword: its coset modulo `V_k`. -/
def label (C : Submodule (ZMod 2) (Word n)) (k : ℕ) (y : Word n) : Word n ⧸ lowSpan C k :=
  Submodule.Quotient.mk y

open Classical in
/-- **Entropy of the local-move component label.** For a uniform codeword of `C`, the
component label `K` (equivalently the coset modulo `V_k`) has entropy
`H(K) = log (|C| / |V_k|)` nats, i.e. `r - A_k` bits for `|C| = 2^r`, `|V_k| = 2^{A_k}`. -/
theorem component_label_entropy (C : Submodule (ZMod 2) (Word n)) (k : ℕ) :
    ∑ c ∈ (codeSet C).image (label C k),
        negMulLog ((((codeSet C).filter (fun y => label C k y = c)).card : ℝ) /
          (codeSet C).card) =
      log (((codeSet C).card : ℝ) /
        (univ.filter (fun v : Word n => v ∈ lowSpan C k)).card) := by
  apply uniform_label_entropy
  · exact Finset.card_pos.mpr ⟨0, by simp⟩
  · exact ⟨0, by simp [codeSet]⟩
  · intro x hx
    have hxC : x ∈ C := (Finset.mem_filter.mp hx).2
    have hset : (codeSet C).filter (fun y => label C k y = label C k x) =
        univ.filter (fun y => y - x ∈ lowSpan C k) := by
      ext y
      simp only [codeSet, label, Finset.mem_filter, Finset.mem_univ, true_and,
        Submodule.Quotient.eq]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        refine ⟨?_, h⟩
        have e : y = (y - x) + x := by abel
        rw [e]
        exact C.add_mem (lowSpan_le C k h) hxC
    rw [hset]
    exact component_card x

end Nightfall.GEv6.LocalMove
