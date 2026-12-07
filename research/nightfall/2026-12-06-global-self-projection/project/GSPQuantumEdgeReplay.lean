import GSPQuantumAttainment

namespace Nightfall.GSP.Manuscript
open scoped BigOperators InnerProductSpace
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Quantum

noncomputable section

section Edge
variable {I A : Type} [Fintype I] [DecidableEq I]
variable {Z O : I → Type} [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
  [∀ i,Fintype (O i)] [∀ i,DecidableEq (O i)]

abbrev EdgeInputs (Z : I → Type) (P : I → Prop) := (j : { j : I // P j }) → Z j.1

def edgeRestrict (P : I → Prop) (z : Plant Z) : EdgeInputs Z P := fun j => z j.1

/-- Implement a fixed graph for one tick: send only copies of the basis
label along allowed edges, then apply local deterministic measure/prepare
channels to those messages and to the local record wire. -/
theorem basis_edge_implementation
    (N : A → I → I → Prop) (next : A → Plant Z → Plant Z) (out : Plant Z → Plant O)
    (base : Plant Z) (h : BasisGraphDynamics N next out) :
    ∃ (recv : (a : A) → (i : I) → EdgeInputs Z (N a i) → Z i)
      (obs : (i : I) → Z i → O i),
      (∀ a i z, recv a i (edgeRestrict (N a i) z) = next a z i) ∧
      (∀ i z,obs i (z i) = out z i) := by
  classical
  let ext (P : I → Prop) (x : EdgeInputs Z P) : Plant Z :=
    fun j => if hj : P j then x ⟨j,hj⟩ else base j
  let r (a : A) (i : I) (x : EdgeInputs Z (N a i)) := next a (ext (N a i) x) i
  let o (i : I) (x : Z i) := out (Function.update base i x) i
  refine ⟨r,o,?_,?_⟩
  · intro a i z
    apply h.1
    intro j hj
    simp [r,ext,edgeRestrict,hj]
  · intro i z
    apply h.2.1
    simp [o]

/-- Exact quantum behavior of the local recipient command on the messages
actually available to the recipient; the product input contains no
coordinate from a forbidden sender. -/
theorem received_basis_channel (P : I → Prop) [Fintype { j : I // P j }]
    [DecidableEq { j : I // P j }] (i : I) (recv : EdgeInputs Z P → Z i)
    (x : EdgeInputs Z P) :
    SameDensity (outputEnsemble (classicalMapKraus recv) (fun _ : Unit => classicalBasis x))
      (fun _ : Unit => classicalBasis (recv x)) :=
  classical_basis_map recv x

/-- The local measurement may be copied to each outgoing edge, or sent
to none, without changing the stored basis label. -/
theorem measured_basis_copies {L J : Type} [Fintype L] [DecidableEq L]
    [Fintype J] [DecidableEq J] (s : L) :
    SameDensity
      (outputEnsemble (classicalMapKraus (fun l : L => (l,fun _ : J => l)))
        (fun _ : Unit => classicalBasis s))
      (fun _ : Unit => classicalBasis (s,fun _ : J => s)) :=
  classical_basis_map _ s

/-- The factored local rule gives the same simulated states at every prefix.
The statement is one deterministic process for all times, not unrelated
terminal-record channels chosen after the fact. -/
theorem edge_prefix_replay (N : A → I → I → Prop)
    (next : A → Plant Z → Plant Z) (out : Plant Z → Plant O)
    (recv : (a : A) → (i : I) → EdgeInputs Z (N a i) → Z i)
    (obs : (i : I) → Z i → O i)
    (hn : ∀ a i z,recv a i (edgeRestrict (N a i) z) = next a z i)
    (ho : ∀ i z,obs i (z i) = out z i)
    (z : Plant Z) (w : List A) :
    ∀ t i,
      let xs := run (fun a x j => recv a j (edgeRestrict (N a j) x)) (w.take t) z
      (xs i,obs i (xs i)) = ((run next (w.take t) z) i, out (run next (w.take t) z) i) := by
  have hh : (fun a (x : Plant Z) j => recv a j (edgeRestrict (N a j) x)) = next := by
    funext a x j
    exact hn a j x
  intro t i
  rw [hh]
  dsimp only
  rw [ho i (run next (w.take t) z)]

end Edge
end
end Nightfall.GSP.Manuscript
