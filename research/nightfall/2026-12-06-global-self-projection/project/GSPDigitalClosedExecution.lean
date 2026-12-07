import GSPDigitalJoint

namespace Nightfall.GSP.Digital
open scoped BigOperators
open Nightfall.GSP.Feedback

noncomputable section

variable {I : Type} {S A O G : I → Type}

def codeNetwork {X : I → Type} {b : I → ℕ}
    (e : (i : I) → X i → Bits (b i)) (x : Network X) :
    Network (fun i => Bits (b i)) := fun i => e i (x i)

def joinController (ctrl : (i : I) → G i → O i → A i × G i)
    (g : Network G) (o : Network O) : Network A × Network G :=
  ((fun i => (ctrl i (g i) (o i)).1),(fun i => (ctrl i (g i) (o i)).2))

/-- One set of gates for a closed digital execution. The state carried
between ticks is exactly one packed plant and one packed controller
label at each node. Records and actions are outputs, not extra memory. -/
theorem graph_local_digital_trace {bn ba bo bg : I → ℕ}
    (N : I → I → Prop) (step : Network A → Network S → Network S)
    (out : (i : I) → S i → O i) (ctrl : (i : I) → G i → O i → A i × G i)
    (es : (i : I) → S i → Bits (bn i)) (ea : (i : I) → A i → Bits (ba i))
    (eo : (i : I) → O i → Bits (bo i)) (eg : (i : I) → G i → Bits (bg i))
    (hs : ∀ i, Function.Injective (es i)) (ha : ∀ i, Function.Injective (ea i))
    (ho : ∀ i, Function.Injective (eo i)) (hg : ∀ i, Function.Injective (eg i))
    (hgraph : ∀ i a a' s s', a i = a' i →
      (∀ j, N i j → s j = s' j) → step a s i = step a' s' i)
    (nw nc : I → ℕ)
    (wire : (i : I) → Fin (nw i) ≃ LocalWire N bn ba i)
    (cw : (i : I) → Fin (nc i) ≃ (Fin (bg i) ⊕ Fin (bo i))) :
    ∃ (cs : (i : I) → Fin (bn i) → Circuit (nw i))
      (cr : (i : I) → Fin (bo i) → Circuit (bn i))
      (ca : (i : I) → Fin (ba i) → Circuit (nc i))
      (cg : (i : I) → Fin (bg i) → Circuit (nc i)),
      let fb := fun a s i j =>
        eval (fun p => localWires N i a s (wire i p)) (cs i j)
      let rb := fun (s : Network (fun i => Bits (bn i))) i j =>
        eval (s i) (cr i j)
      let kb := fun (g : Network (fun i => Bits (bg i)))
          (o : Network (fun i => Bits (bo i))) =>
        ((fun i j => eval (fun p => Sum.elim (g i) (o i) (cw i p)) (ca i j)),
         (fun i j => eval (fun p => Sum.elim (g i) (o i) (cw i p)) (cg i j)))
      ∀ x g t, closedObs fb rb kb (codeNetwork es x,codeNetwork eg g) t =
        let r := closedObs step (fun x i => out i (x i)) (joinController ctrl) (x,g) t
        (codeNetwork eo r.1,codeNetwork ea r.2.1,codeNetwork eg r.2.2) := by
  obtain ⟨cs,hcs⟩ := compile_graph_transition N step es ea hs ha hgraph nw wire
  obtain ⟨cr,ca,cg,hcr,hca,hcg⟩ := compile_local_io out ctrl es ea eo eg hs ho hg nc cw
  refine ⟨cs,cr,ca,cg,?_⟩
  dsimp only
  intro x g
  refine encoded_feedback_trace _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ x g
  · intro a x
    funext i j
    exact hcs i j a x
  · intro x
    funext i j
    exact hcr i j (x i)
  · intro g o
    apply Prod.ext
    · funext i j
      exact hca i j (g i) (o i)
    · funext i j
      exact hcg i j (g i) (o i)

/-- Minimum per-node code choices coexist for the whole graph, and
the combined number of persistent bits is the sum of the two minima. -/
theorem combined_minimum_codes [Fintype I]
    [∀ i, Fintype (S i)] [∀ i, Fintype (G i)] :
    (∃ (es : (i : I) → S i → Bits (Nat.clog 2 (Fintype.card (S i))))
      (eg : (i : I) → G i → Bits (Nat.clog 2 (Fintype.card (G i)))),
      (∀ i,Function.Injective (es i)) ∧ (∀ i,Function.Injective (eg i))) ∧
    ∀ (bs bg : I → ℕ) (es : (i : I) → S i → Bits (bs i))
      (eg : (i : I) → G i → Bits (bg i)),
      (∀ i,Function.Injective (es i)) → (∀ i,Function.Injective (eg i)) →
      (∑ i, (Nat.clog 2 (Fintype.card (S i)) + Nat.clog 2 (Fintype.card (G i)))) ≤
      (∑ i, (bs i + bg i)) := by
  refine ⟨⟨fun i => minimumCode (S i),fun i => minimumCode (G i),
    fun i => minimumCode_injective (S i),fun i => minimumCode_injective (G i)⟩,?_⟩
  intro bs bg es eg hs hg
  apply Finset.sum_le_sum
  intro i hi
  exact add_le_add ((binary_register_minimum (S i) _).1 ⟨es i,hs i⟩)
    ((binary_register_minimum (G i) _).1 ⟨eg i,hg i⟩)

end
end Nightfall.GSP.Digital
