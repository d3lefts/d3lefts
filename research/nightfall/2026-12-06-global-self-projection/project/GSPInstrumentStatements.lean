import GSPManuscriptControlledEndpoints

namespace Nightfall.GSP.Instrument
open scoped BigOperators
open Nightfall.GEv6
noncomputable section

/-- Finite joint next-state/record instrument, including randomized records.
The policy chooses its action from the preceding transcript only. -/
abbrev Kernel (A S O : Type) := A → S → S × O → ℝ
abbrev Policy (A O : Type) := List (A × O) → A → ℝ

def Lawful {A S O : Type} [Fintype S] [Fintype O] (K : Kernel A S O) : Prop :=
  (∀ a x u,0 ≤ K a x u) ∧ (∀ a x,∑ u,K a x u = 1)

def Causal {A O : Type} [Fintype A] (π : Policy A O) : Prop :=
  (∀ h a,0 ≤ π h a) ∧ (∀ h,∑ a,π h a=1)

def jointPush {A S R O : Type} [Fintype S] [DecidableEq R]
    (e : S → R) (K : Kernel A S O) (a : A) (x : S) (r : R) (o : O) : ℝ :=
  sliceMass e (fun y => K a x (y,o)) r

def Lumpable {A S R O : Type} [Fintype S] [DecidableEq R]
    (e : S → R) (K : Kernel A S O) (L : Kernel A R O) : Prop :=
  ∀ a x r o,jointPush e K a x r o=L a (e x) (r,o)

/-- The actual transcript and terminal-state joint mass under a causal
policy. The accumulated transcript is visible to the policy, not the
hidden state. The final test can be an arbitrary function of the final
state, including a terminal reduced-state indicator. -/
def historyLaw {A S O : Type} [Fintype S]
    (K : Kernel A S O) (π : Policy A O) (f : S → ℝ) :
    List (A × O) → List (A × O) → S → ℝ
  | _,[],x => f x
  | past,(a,o)::w,x =>
    π past a * ∑ y,K a x (y,o) * historyLaw K π f (past ++ [(a,o)]) w y

/-- Exact printed operational foundation: the one-step joint condition
is sufficient for every adaptive history and final reduced-state test,
and is necessary for exact joint one-step state/record preservation. -/
def ExactInstrumentClaim : Prop :=
  ∀ {A S R O : Type} [Fintype S] [Fintype R] [DecidableEq R]
    (e : S → R) (K : Kernel A S O) (L : Kernel A R O),
    Lumpable e K L ↔
    ∀ (π : Policy A O) (f : R → ℝ) past w x,
      historyLaw K π (f ∘ e) past w x =
      historyLaw L π f past w (e x)

/-- A finite type of all action-record transcripts of the given length.
The inductive shape exposes the first outcome and the remaining path. -/
def Path (A O : Type) : ℕ → Type
  | 0 => Unit
  | t+1 => (A × O) × Path A O t

instance pathFintype (A O : Type) [Fintype A] [Fintype O] (t : ℕ) :
    Fintype (Path A O t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ t ih =>
    letI : Fintype (Path A O t) := ih
    exact inferInstanceAs (Fintype ((A × O) × Path A O t))

/-- Actual transcript law, after summing the terminal hidden state. -/
def pathLaw {A S O : Type} [Fintype S]
    (K : Kernel A S O) (π : Policy A O) :
    (t : ℕ) → List (A × O) → S → Path A O t → ℝ
  | 0,_,_,_ => 1
  | t+1,past,x,h =>
    π past h.1.1 * ∑ y,K h.1.1 x (y,h.1.2) *
      pathLaw K π t (past ++ [h.1]) y h.2

def overlap {T : Type} [Fintype T] (p q : T → ℝ) : ℝ :=
  ∑ x,min (p x) (q x)

/-- TV as half the L1 distance of actual finite probability masses. -/
def tv {T : Type} [Fintype T] (p q : T → ℝ) : ℝ :=
  (∑ x,|p x-q x|)/2

/-- Same encoded state initially, same causal policy, and uniform
conditional one-step joint state/record TV error: the exact printed
multi-tick bound. Both kernels are normalized, as are policy rows. -/
def AdaptiveTVClaim : Prop :=
  ∀ {A S O : Type} [Fintype A] [Fintype S] [Fintype O]
    (K L : Kernel A S O) (π : Policy A O) (ε : ℝ),
    Lawful K → Lawful L → Causal π → 0≤ε → ε≤1 →
    (∀ a x,tv (K a x) (L a x)≤ε) →
    ∀ t past x,tv (pathLaw K π t past x) (pathLaw L π t past x)≤1-(1-ε)^t

end
end Nightfall.GSP.Instrument
