import GSPCore
import GSPContext

namespace Nightfall.GSP.Feedback

/-- A controller may be a joint product of local controllers. Its finite
register is retained, and the next action is selected from the current
record and controller state only. -/
def closedStep {A X O G : Type} (step : A → X → X) (out : X → O)
    (ctrl : G → O → A × G) (p : X × G) : X × G :=
  let a := ctrl p.2 (out p.1)
  (step a.1 p.1,a.2)

def closedRun {A X O G : Type} (step : A → X → X) (out : X → O)
    (ctrl : G → O → A × G) (p : X × G) : ℕ → X × G
  | 0 => p
  | t+1 => closedStep step out ctrl (closedRun step out ctrl p t)

def closedObs {A X O G : Type} (step : A → X → X) (out : X → O)
    (ctrl : G → O → A × G) (p : X × G) (t : ℕ) : O × A × G :=
  let z := closedRun step out ctrl p t
  (out z.1,(ctrl z.2 (out z.1)).1,z.2)

/-- Cross-model word equivalence is a bisimulation on histories, even
when the microscopic plant and replacement have different state types. -/
def CrossTrace {A X Z O : Type}
    (f : A → X → X) (g : A → Z → Z)
    (o : X → O) (p : Z → O) (x : X) (z : Z) : Prop :=
  ∀ w : List A, o (run f w x)=p (run g w z)

theorem cross_after {A X Z O : Type}
    {f : A → X → X} {g : A → Z → Z} {o : X → O} {p : Z → O}
    {x : X} {z : Z} (h : CrossTrace f g o p x z) (a : A) :
    CrossTrace f g o p (f a x) (g a z) :=
  fun w => h (a::w)

/-- This is the feedback preservation claim of Corollary 8.1, including
actions and the original internal controller registers at all ticks.
It does not assume strong homomorphic equality of the plant states. -/
theorem embedded_feedback {A X Z O G : Type}
    (f : A → X → X) (g : A → Z → Z)
    (o : X → O) (p : Z → O) (ctrl : G → O → A × G)
    (x : X) (z : Z) (c : G) (h : CrossTrace f g o p x z) :
    ∀ t, closedObs f o ctrl (x,c) t=closedObs g p ctrl (z,c) t := by
  have hrun : ∀ t, let a := closedRun f o ctrl (x,c) t
    let b := closedRun g p ctrl (z,c) t
    a.2=b.2 ∧ CrossTrace f g o p a.1 b.1 := by
    intro t
    induction t with
    | zero => exact ⟨rfl,h⟩
    | succ t ih =>
      dsimp only at ih ⊢
      obtain ⟨hc,htrace⟩ := ih
      have ho := htrace []
      change o (closedRun f o ctrl (x,c) t).1 =
        p (closedRun g p ctrl (z,c) t).1 at ho
      have ha : ctrl (closedRun f o ctrl (x,c) t).2
          (o (closedRun f o ctrl (x,c) t).1) =
        ctrl (closedRun g p ctrl (z,c) t).2
          (p (closedRun g p ctrl (z,c) t).1) := by rw [hc,ho]
      simp only [closedRun,closedStep]
      rw [ha]
      exact ⟨rfl,cross_after htrace _⟩
  intro t
  obtain ⟨hc,hh⟩ := hrun t
  have ho := hh []
  change o (closedRun f o ctrl (x,c) t).1 =
    p (closedRun g p ctrl (z,c) t).1 at ho
  simp only [closedObs]
  rw [hc,ho]

end Nightfall.GSP.Feedback
