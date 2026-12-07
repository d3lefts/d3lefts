import GSPRecurrentInformation
import GSPExactExampleCompletion

namespace Nightfall.GSP.Examples
open scoped BigOperators
noncomputable section
variable {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Fintype V]

/-- All non-self edges of the actual star. The target is the next
receiving register when only the sending register varies. -/
def starEdgeTarget (e : Bool×J) (v : V) : V :=
  if e.1 then
    (starStep (⟨v,fun _=>0⟩ : StarState J V)).a e.2
  else
    (starStep (⟨0,fun j=>if j=e.2 then v else 0⟩ : StarState J V)).c

theorem star_edge_target (e : Bool×J) (v : V) :
    starEdgeTarget e v=v := by
  cases e with
  | mk b j => cases b <;> simp [starEdgeTarget,starStep]

/-- All non-self edges of the cancellation graph, with the literal
receiving-register update and the signed b-edge. -/
inductive CancelEdge (J : Type)
  | a_c
  | b_c
  | x_a (j : J)
  | x_b (j : J)
  | c_x (j : J)

def cancelEdgeTarget (e : CancelEdge J) (v : V) : V :=
  match e with
  | .a_c => (cancelStep (⟨0,v,0,fun _=>0⟩ : CancelState J V)).c
  | .b_c => (cancelStep (⟨0,0,v,fun _=>0⟩ : CancelState J V)).c
  | .x_a j => (cancelStep (⟨0,0,0,fun i=>if i=j then v else 0⟩ : CancelState J V)).a
  | .x_b j => (cancelStep (⟨0,0,0,fun i=>if i=j then v else 0⟩ : CancelState J V)).b
  | .c_x j => (cancelStep (⟨v,0,0,fun _=>0⟩ : CancelState J V)).x j

theorem cancel_edge_target (e : CancelEdge J) (v : V) :
    cancelEdgeTarget e v=(match e with | .x_b _ => -v | _=>v) := by
  cases e <;> simp [cancelEdgeTarget,cancelStep]

theorem star_exact_edge_width (e : Bool×J) {W L : Type} [Fintype W]
    (send : V→W) (recv : W→L) (encode : V→L) (hi : Function.Injective encode)
    (h : ∀ v,recv (send v)=encode (starEdgeTarget e v)) :
    Fintype.card V≤Fintype.card W := by
  apply injective_edge_width send recv (encode∘starEdgeTarget e)
  · intro u v huv
    apply hi at huv
    simpa [Function.comp_apply,star_edge_target] using huv
  · exact h

theorem cancellation_exact_edge_width (e : CancelEdge J) {W L : Type} [Fintype W]
    (send : V→W) (recv : W→L) (encode : V→L) (hi : Function.Injective encode)
    (h : ∀ v,recv (send v)=encode (cancelEdgeTarget e v)) :
    Fintype.card V≤Fintype.card W := by
  apply injective_edge_width send recv (encode∘cancelEdgeTarget e)
  · intro u v huv
    have he := hi huv
    cases e <;> simpa [cancel_edge_target] using he
  · exact h

omit [Fintype V] in
theorem star_edge_attainment (e : Bool×J) :
    ∃ send recv : V→V, ∀ v,recv (send v)=starEdgeTarget e v :=
  ⟨id,starEdgeTarget e,fun _=>rfl⟩

omit [Fintype V] in
theorem cancellation_edge_attainment (e : CancelEdge J) :
    ∃ send recv : V→V, ∀ v,recv (send v)=cancelEdgeTarget e v :=
  ⟨id,cancelEdgeTarget e,fun _=>rfl⟩

end
end Nightfall.GSP.Examples
