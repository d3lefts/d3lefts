import Mathlib

/-! # Section 3: history trees and the realization law (definitions and statements) -/

open MeasureTheory ProbabilityTheory

namespace Nightfall.Realization

/-- Nodes of the graded tree with horizon `N` and admissible next labels `next h`. -/
inductive IsNode {S : Type} (N : ℕ) (next : List S → Finset S) : List S → Prop
  | nil : IsNode N next []
  | snoc {h : List S} {e : S} : IsNode N next h → h.length < N → e ∈ next h →
      IsNode N next (h ++ [e])

/-- Axiom H-1, the tree: a horizon and a finite nonempty set of next labels at every nonterminal
node. -/
structure HistTree (S : Type) where
  N : ℕ
  next : List S → Finset S
  next_nonempty : ∀ h, IsNode N next h → h.length < N → (next h).Nonempty

/-- `h` is an admissible history. -/
def HistTree.Node {S : Type} (T : HistTree S) (h : List S) : Prop := IsNode T.N T.next h

/-- Axiom H-1, the kernel: a probability distribution on the next labels at every nonterminal
node. -/
structure HistKernel {S : Type} (T : HistTree S) where
  p : List S → S → ℝ
  nonneg : ∀ h, T.Node h → h.length < T.N → ∀ e ∈ T.next h, 0 ≤ p h e
  sum_one : ∀ h, T.Node h → h.length < T.N → ∑ e ∈ T.next h, p h e = 1

/-- `Ω_h^{(m)}`: admissible continuation words of length `m` after `h`, (3.2). -/
def HistTree.Omega {S : Type} (T : HistTree S) (h : List S) (m : ℕ) : Set (List S) :=
  {u | u.length = m ∧ ∀ k, 1 ≤ k → k ≤ m → T.Node (h ++ u.take k)}

/-- The continuation probability `p(u | h)`, (3.3). -/
def HistKernel.cp {S : Type} {T : HistTree S} (K : HistKernel T) : List S → List S → ℝ
  | _, [] => 1
  | h, e :: u => K.p h e * K.cp (h ++ [e]) u

/-- The prefix weight `w(h) = p(h | ∅)`. -/
def HistKernel.w {S : Type} {T : HistTree S} (K : HistKernel T) (h : List S) : ℝ := K.cp [] h

/-- Complete branches. -/
def HistTree.Branch {S : Type} (T : HistTree S) : Type :=
  {ω : List S // T.Node ω ∧ ω.length = T.N}

instance {S : Type} (T : HistTree S) : MeasurableSpace T.Branch := ⊤

instance {S : Type} (T : HistTree S) : DiscreteMeasurableSpace T.Branch := ⟨fun _ => trivial⟩

/-- The cylinder `[v]`. -/
def HistTree.cyl {S : Type} (T : HistTree S) (v : List S) : Set T.Branch := {ω | v <+: ω.1}

/-- The history-tree law: mass `w(ω)` at every complete branch. -/
noncomputable def HistKernel.law {S : Type} {T : HistTree S} (K : HistKernel T) :
    Measure T.Branch :=
  Measure.sum fun ω : T.Branch => ENNReal.ofReal (K.w ω.1) • Measure.dirac ω

/-- The realization update (3.1): the longer realized word with its continuation space. -/
def HistTree.update {S : Type} (T : HistTree S) (h : List S) (e : S) :
    List S × Set (List S) := (h ++ [e], T.Omega (h ++ [e]) (T.N - (h ++ [e]).length))

/-- **Theorem 3.1.** -/
def claim_3_1 : Prop :=
  ∀ (S : Type) (T : HistTree S) (K : HistKernel T),
    (∀ h, T.Node h → ∀ m, h.length + m ≤ T.N →
      (T.Omega h m).Finite ∧ (∀ u ∈ T.Omega h m, 0 ≤ K.cp h u) ∧
        ∑ᶠ u ∈ T.Omega h m, K.cp h u = 1) ∧
    (∀ h u₁ u₂, K.cp h (u₁ ++ u₂) = K.cp h u₁ * K.cp (h ++ u₁) u₂) ∧
    (∀ h e f, K.cp h [e, f] = K.p h e * K.p (h ++ [e]) f) ∧
    (IsProbabilityMeasure K.law ∧
      (∀ v, T.Node v → K.law (T.cyl v) = ENNReal.ofReal (K.w v)) ∧
      ∀ μ : Measure T.Branch, (∀ v, T.Node v → μ (T.cyl v) = ENNReal.ofReal (K.w v)) →
        μ = K.law) ∧
    (∀ h, T.Node h → 0 < K.w h →
      K.law[|T.cyl h] (T.cyl h)ᶜ = 0 ∧
      Set.BijOn (fun u => h ++ u) (T.Omega h (T.N - h.length)) (Subtype.val '' T.cyl h) ∧
      ∀ ω : T.Branch, ∀ u, ω.1 = h ++ u → K.law[|T.cyl h] {ω} = ENNReal.ofReal (K.cp h u))

open Classical in
/-- The Boolean valuation at a node, (3.4). -/
noncomputable def valuation {S : Type} (h : List S) (B : Set (List S)) : Bool := decide (h ∈ B)

/-- The proposition "outcome `e` occurred after `h`". -/
def occurred {S : Type} (h : List S) (e : S) : Set (List S) := {g | (h ++ [e]) <+: g}

/-- **Proposition 3.2**, with the homomorphism property of the valuation. -/
def claim_3_2 : Prop :=
  (∀ (S : Type) (h : List S) (A B : Set (List S)),
    valuation h (A ∩ B) = (valuation h A && valuation h B) ∧
    valuation h (A ∪ B) = (valuation h A || valuation h B) ∧
    valuation h Aᶜ = !valuation h A) ∧
  (∀ (S : Type) (h h' : List S) (e f : S), e ≠ f → (h ++ [f]) <+: h' →
    valuation h' (occurred h e) = false ∧ valuation h' (occurred h f) = true) ∧
  ∃ (T : HistTree Bool) (K : HistKernel T) (h h' : List Bool) (e : Bool),
    T.Node h ∧ T.Node h' ∧ e ∈ T.next h ∧ h <+: h' ∧
      valuation h' (occurred h e) = false ∧ K.p h e = 1 / 2

/-- **Lemma 3.3.** -/
def claim_3_3 : Prop :=
  ∀ (S : Type) (T : HistTree S),
    {h | T.Node h}.Finite ∧
    (∀ h : List S, h <+: h) ∧ (∀ h h' : List S, h <+: h' → h' <+: h → h = h') ∧
    (∀ h h' h'' : List S, h <+: h' → h' <+: h'' → h <+: h'') ∧
    (∀ h : List S, [] <+: h) ∧
    (∀ (h : List S) (e : S), h <+: h ++ [e] ∧ h ≠ h ++ [e]) ∧
    (∀ h u v : List S, h ++ u = h ++ v → u = v) ∧
    ∀ (h : List S) (e₁ e₂ : S), T.Node (h ++ [e₁]) → T.Node (h ++ [e₁, e₂]) →
      T.update (T.update h e₁).1 e₂ =
        (h ++ [e₁, e₂], T.Omega (h ++ [e₁, e₂]) (T.N - (h ++ [e₁, e₂]).length))

/-- A discrete process `X_0, …, X_N` is Markov for its natural filtration: conditioning the next
step on any event of its past, inside a value of the present, gives the same law as conditioning on
the present alone. -/
def IsMarkovSeq {Ω C : Type} [MeasurableSpace Ω] (μ : Measure Ω) (N : ℕ) (X : ℕ → Ω → C) : Prop :=
  ∀ n < N, ∀ A : Set Ω, MeasurableSet[⨆ k ≤ n, MeasurableSpace.comap (X k) ⊤] A →
    ∀ x y : C, μ (A ∩ {ω | X n ω = x}) ≠ 0 →
      μ[|A ∩ {ω | X n ω = x}] {ω | X (n + 1) ω = y} = μ[|{ω | X n ω = x}] {ω | X (n + 1) ω = y}

/-- The node chain `H_n`. -/
def HistTree.H {S : Type} (T : HistTree S) (n : ℕ) (ω : T.Branch) : List S := ω.1.take n

/-- **Proposition 3.4.** The node chain is Markov with kernel `p(e | h)`. A coarse projection need
not be Markov, and nodes with equal coarse configuration can have different continuation laws. -/
def claim_3_4 : Prop :=
  (∀ (S : Type) (T : HistTree S) (K : HistKernel T),
    IsMarkovSeq K.law T.N T.H ∧
    ∀ h, T.Node h → h.length < T.N → 0 < K.w h → ∀ e ∈ T.next h,
      K.law[|{ω | T.H h.length ω = h}] {ω | T.H (h.length + 1) ω = h ++ [e]} =
        ENNReal.ofReal (K.p h e)) ∧
  ∃ (T : HistTree Bool) (K : HistKernel T) (x : List Bool → ℕ),
    ¬ IsMarkovSeq K.law T.N (fun n ω => x (T.H n ω)) ∧
    ∃ a b : List Bool, T.Node a ∧ T.Node b ∧ a ≠ b ∧ a.length = b.length ∧ a.length < T.N ∧
      x a = x b ∧ 0 < K.w a ∧ 0 < K.w b ∧
      ∃ d : ℕ, K.law[|{ω | T.H a.length ω = a}] {ω | x (T.H (a.length + 1) ω) = d} ≠
        K.law[|{ω | T.H b.length ω = b}] {ω | x (T.H (b.length + 1) ω) = d}

end Nightfall.Realization
