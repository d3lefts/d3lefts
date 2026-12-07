import GSPDigitalClosedExecution

namespace Nightfall.GSP.Digital
open scoped BigOperators
open Nightfall.GSP.Manuscript Nightfall.GSP.Feedback

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
variable {S A O G : I → Type}
  [∀ i,Fintype (A i)] [∀ i,Fintype (O i)] [∀ i,Fintype (G i)]

/-- The same universal contextual quotient works for every controller.
The returned circuits run only on the graph-local input wires, and the
initialization and joint trace are those of the original microscopic plant. -/
theorem contextual_graph_digital_81
    (N : I → I → Prop) (step : Plant A → Plant S → Plant S)
    (out : (i : I) → S i → O i)
    (hgraph : ∀ i a a' s s',a i=a' i →
      (∀ j,N i j → s j=s' j) → step a s i=step a' s' i)
    (ctrl : (i : I) → G i → O i → A i × G i)
    [∀ i,Fintype (Class (TraceEq step (fun s i => out i (s i)))
      (trace_equivalence step (fun s i => out i (s i))) i)] :
    let o := fun (s : Plant S) i => out i (s i)
    let E := TraceEq step o
    let hE := trace_equivalence step o
    let Q := fun i => Class E hE i
    let bz := fun i => Nat.clog 2 (Fintype.card (Q i))
    let ba := fun i => Nat.clog 2 (Fintype.card (A i))
    let bo := fun i => Nat.clog 2 (Fintype.card (O i))
    let bg := fun i => Nat.clog 2 (Fintype.card (G i))
    ∃ (nz ng : I → ℕ) (wire : (i : I) → Fin (nz i) ≃ LocalWire N bz ba i)
      (cw : (i : I) → Fin (ng i) ≃ Fin (bg i) ⊕ Fin (bo i))
      (cs : (i : I) → Fin (bz i) → Circuit (nz i))
      (cr : (i : I) → Fin (bo i) → Circuit (bz i))
      (ca : (i : I) → Fin (ba i) → Circuit (ng i))
      (cg : (i : I) → Fin (bg i) → Circuit (ng i)),
      let fb := fun a s i j => eval (fun p => localWires N i a s (wire i p)) (cs i j)
      let rb := fun (s : Network (fun i => Bits (bz i))) i j => eval (s i) (cr i j)
      let kb := fun (g : Network (fun i => Bits (bg i)))
          (z : Network (fun i => Bits (bo i))) =>
        ((fun i j => eval (fun p => Sum.elim (g i) (z i) (cw i p)) (ca i j)),
         (fun i j => eval (fun p => Sum.elim (g i) (z i) (cw i p)) (cg i j)))
      let ez := fun i => minimumCode (Q i)
      let ea := fun i => minimumCode (A i)
      let eo := fun i => minimumCode (O i)
      let eg := fun i => minimumCode (G i)
      ∀ x g t, closedObs fb rb kb (codeNetwork ez (classMap E hE x),codeNetwork eg g) t =
        let z := closedObs step o (joinController ctrl) (x,g) t
        (codeNetwork eo z.1,codeNetwork ea z.2.1,codeNetwork eg z.2.2) := by
  classical
  dsimp only
  let o := fun (s : Plant S) i => out i (s i)
  let E := TraceEq step o
  let hE := trace_equivalence step o
  let Q := fun i => Class E hE i
  obtain ⟨r,hr,hN,hw,hclosed⟩ :=
    embedded_realization_81 I S A O step out N hgraph
  let next := weakStep step (fun i => Quotient.mk (contextSetoid E hE i)) r
  let read := fun i z => out i (r i z)
  let bz := fun i => Nat.clog 2 (Fintype.card (Q i))
  let ba := fun i => Nat.clog 2 (Fintype.card (A i))
  let bo := fun i => Nat.clog 2 (Fintype.card (O i))
  let bg := fun i => Nat.clog 2 (Fintype.card (G i))
  letI : ∀ i,Fintype (LocalWire N bz ba i) := fun i => Fintype.ofFinite _
  let nz := fun i => Fintype.card (LocalWire N bz ba i)
  let ng := fun i => Fintype.card (Fin (bg i) ⊕ Fin (bo i))
  let wire : (i : I) → Fin (nz i) ≃ LocalWire N bz ba i :=
    fun i => (Fintype.equivFin _).symm
  let cw : (i : I) → Fin (ng i) ≃ Fin (bg i) ⊕ Fin (bo i) :=
    fun i => (Fintype.equivFin _).symm
  obtain ⟨cs,cr,ca,cg,hh⟩ := graph_local_digital_trace N next read ctrl
    (fun i => minimumCode (Q i)) (fun i => minimumCode (A i))
    (fun i => minimumCode (O i)) (fun i => minimumCode (G i))
    (fun i => minimumCode_injective (Q i)) (fun i => minimumCode_injective (A i))
    (fun i => minimumCode_injective (O i)) (fun i => minimumCode_injective (G i))
    hN nz ng wire cw
  refine ⟨nz,ng,wire,cw,cs,cr,ca,cg,?_⟩
  intro x g t
  have hz := hh (classMap E hE x) g t
  dsimp only at hz ⊢
  rw [hz]
  have he : closedObs step o (joinController ctrl) (x,g) t =
      closedObs next (fun x i => read i (x i)) (joinController ctrl)
        (classMap E hE x,g) t := hclosed G ctrl x g t
  rw [he]

end
end Nightfall.GSP.Digital
