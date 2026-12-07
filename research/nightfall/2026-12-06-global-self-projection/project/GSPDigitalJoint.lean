import GSPDigitalRealization
import GSPManuscriptControlledEndpoints

namespace Nightfall.GSP.Digital
open scoped BigOperators
open Nightfall.GSP.Manuscript
open Nightfall.GSP.Feedback

noncomputable section

abbrev Bits (n : ℕ) := Fin n → Bool

/-- Compile on a prescribed wire encoding, without choosing a competing code. -/
theorem circuit_on_code {S : Type} {n : ℕ} (e : S → Bits n)
    (he : Function.Injective e) (f : S → Bool) :
    ∃ c : Circuit n, ∀ s, eval (e s) c = f s := by
  classical
  let ext : Bits n → Bool := fun b =>
    if h : ∃ s, e s = b then f (Classical.choose h) else false
  obtain ⟨c,hc⟩ := finite_truth_table ext
  refine ⟨c,fun s => ?_⟩
  rw [hc]
  unfold ext
  rw [dif_pos (show ∃ t, e t = e s from ⟨s,rfl⟩)]
  exact congrArg f (he (Classical.choose_spec (show ∃ t, e t = e s from ⟨s,rfl⟩)))

def minimumCode (S : Type) [Fintype S] :
    S → Bits (Nat.clog 2 (Fintype.card S)) :=
  Classical.choose ((binary_register_minimum S _).2 le_rfl)

theorem minimumCode_injective (S : Type) [Fintype S] :
    Function.Injective (minimumCode S) :=
  Classical.choose_spec ((binary_register_minimum S _).2 le_rfl)

variable {I : Type} {S A O G : I → Type}

abbrev Network (V : I → Type) := (i : I) → V i

/-- The wire language exposes only the current local action and the
allowed incoming state labels. It has no wire for any other input. -/
abbrev LocalWire (N : I → I → Prop) (bn ba : I → ℕ) (i : I) :=
  Fin (ba i) ⊕ ((j : {j : I // N i j}) × Fin (bn j.1))

def localWires (N : I → I → Prop) {bn ba : I → ℕ} (i : I)
    (a : Network (fun j => Bits (ba j))) (s : Network (fun j => Bits (bn j))) :
    LocalWire N bn ba i → Bool
  | .inl k => a i k
  | .inr ⟨j,k⟩ => s j.1 k

/-- Graph-local transition circuits evaluated on fixed binary labels.
There are no encodings of extra persistent plant registers. -/
theorem compile_graph_transition {bn ba : I → ℕ} (N : I → I → Prop)
    (step : Network A → Network S → Network S)
    (es : (i : I) → S i → Bits (bn i)) (ea : (i : I) → A i → Bits (ba i))
    (hs : ∀ i, Function.Injective (es i)) (ha : ∀ i, Function.Injective (ea i))
    (hgraph : ∀ i a a' s s', a i = a' i →
      (∀ j, N i j → s j = s' j) → step a s i = step a' s' i)
    (nw : I → ℕ) (wire : (i : I) → Fin (nw i) ≃ LocalWire N bn ba i) :
    ∃ c : (i : I) → Fin (bn i) → Circuit (nw i),
      ∀ i k a s, eval (fun p => localWires N i (fun j => ea j (a j))
        (fun j => es j (s j)) (wire i p)) (c i k) = es i (step a s i) k := by
  classical
  have h : ∀ i (k : Fin (bn i)), ∃ c : Circuit (nw i), ∀ a s,
      eval (fun p => localWires N i (fun j => ea j (a j))
        (fun j => es j (s j)) (wire i p)) c = es i (step a s i) k := by
    intro i k
    let b : Network A × Network S → Bits (nw i) := fun v p =>
      localWires N i (fun j => ea j (v.1 j)) (fun j => es j (v.2 j)) (wire i p)
    let F : Network A × Network S → Bool := fun v => es i (step v.1 v.2 i) k
    have hf (v w : Network A × Network S) (hvw : b v = b w) : F v = F w := by
      have hwire (p : LocalWire N bn ba i) :
          localWires N i (fun j => ea j (v.1 j)) (fun j => es j (v.2 j)) p =
          localWires N i (fun j => ea j (w.1 j)) (fun j => es j (w.2 j)) p := by
        have hp := congrFun hvw ((wire i).symm p)
        simpa [b] using hp
      apply congrArg (fun x => es i x k)
      apply hgraph
      · apply ha i
        funext l
        exact hwire (.inl l)
      · intro j hj
        apply hs j
        funext l
        exact hwire (.inr ⟨⟨j,hj⟩,l⟩)
    let ext : Bits (nw i) → Bool := fun x =>
      if h : ∃ v, b v = x then F (Classical.choose h) else false
    obtain ⟨c,hc⟩ := finite_truth_table ext
    refine ⟨c, fun a s => ?_⟩
    change eval (b (a,s)) c = F (a,s)
    rw [hc]
    unfold ext
    rw [dif_pos (show ∃ v, b v = b (a,s) from ⟨(a,s),rfl⟩)]
    exact hf _ _ (Classical.choose_spec (show ∃ v, b v = b (a,s) from ⟨(a,s),rfl⟩))
  choose c hc using h
  exact ⟨c,hc⟩

/-- All observers and controllers can use the very same established plant,
record and action codes. Controller input wires are only its own register
and its current local record. -/
theorem compile_local_io {bn ba bo bg : I → ℕ}
    (out : (i : I) → S i → O i) (ctrl : (i : I) → G i → O i → A i × G i)
    (es : (i : I) → S i → Bits (bn i)) (ea : (i : I) → A i → Bits (ba i))
    (eo : (i : I) → O i → Bits (bo i)) (eg : (i : I) → G i → Bits (bg i))
    (hs : ∀ i, Function.Injective (es i))
    (ho : ∀ i, Function.Injective (eo i)) (hg : ∀ i, Function.Injective (eg i))
    (nw : I → ℕ) (wire : (i : I) → Fin (nw i) ≃ (Fin (bg i) ⊕ Fin (bo i))) :
    ∃ (cr : (i : I) → Fin (bo i) → Circuit (bn i))
      (ca : (i : I) → Fin (ba i) → Circuit (nw i))
      (cg : (i : I) → Fin (bg i) → Circuit (nw i)),
      (∀ i k s, eval (es i s) (cr i k) = eo i (out i s) k) ∧
      (∀ i k g o, eval (fun p => Sum.elim (eg i g) (eo i o) (wire i p)) (ca i k) =
        ea i (ctrl i g o).1 k) ∧
      (∀ i k g o, eval (fun p => Sum.elim (eg i g) (eo i o) (wire i p)) (cg i k) =
        eg i (ctrl i g o).2 k) := by
  classical
  let enc (i : I) (x : G i × O i) : Bits (nw i) := fun p =>
    Sum.elim (eg i x.1) (eo i x.2) (wire i p)
  have hi (i : I) : Function.Injective (enc i) := by
    intro x y h
    apply Prod.ext
    · apply hg i
      funext j
      simpa [enc] using congrFun h ((wire i).symm (.inl j))
    · apply ho i
      funext j
      simpa [enc] using congrFun h ((wire i).symm (.inr j))
  have hrecord := fun (i : I) (k : Fin (bo i)) => circuit_on_code (es i) (hs i) (fun s => eo i (out i s) k)
  have haction := fun (i : I) (k : Fin (ba i)) => circuit_on_code (enc i) (hi i)
    (fun x => ea i (ctrl i x.1 x.2).1 k)
  have hctrl := fun (i : I) (k : Fin (bg i)) => circuit_on_code (enc i) (hi i)
    (fun x => eg i (ctrl i x.1 x.2).2 k)
  choose cr hr using hrecord
  choose ca ha using haction
  choose cg hh using hctrl
  exact ⟨cr,ca,cg,hr,fun i k g o => ha i k (g,o),fun i k g o => hh i k (g,o)⟩

/-- Encoding commutes with every tick, including actions and register states. -/
theorem encoded_feedback_trace {A X O G AB XB OB GB : Type}
    (f : A → X → X) (r : X → O) (k : G → O → A × G)
    (fb : AB → XB → XB) (rb : XB → OB) (kb : GB → OB → AB × GB)
    (ea : A → AB) (ex : X → XB) (eo : O → OB) (eg : G → GB)
    (hf : ∀ a x, fb (ea a) (ex x) = ex (f a x))
    (hr : ∀ x, rb (ex x) = eo (r x))
    (hk : ∀ g o, kb (eg g) (eo o) = (ea (k g o).1, eg (k g o).2))
    (x : X) (g : G) :
    ∀ t, closedObs fb rb kb (ex x,eg g) t =
      let h := closedObs f r k (x,g) t
      (eo h.1,ea h.2.1,eg h.2.2) := by
  let encode : X × G → XB × GB := fun p => (ex p.1,eg p.2)
  have ht : ∀ t, closedRun fb rb kb (ex x,eg g) t =
      encode (closedRun f r k (x,g) t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [closedRun,closedRun,ih]
      let z := closedRun f r k (x,g) t
      change closedStep fb rb kb (ex z.1,eg z.2) =
        encode (closedStep f r k z)
      simp [closedStep,encode,hr,hk,hf]
  intro t
  unfold closedObs
  rw [ht]
  simp [encode,hr,hk]

end
end Nightfall.GSP.Digital
