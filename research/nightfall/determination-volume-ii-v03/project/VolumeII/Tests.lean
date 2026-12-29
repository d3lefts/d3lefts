import VolumeII.Equation
import VolumeII.Announced
namespace VolumeII.Packed
open Finset Deadline Arrival Parity
open Cases (Word announced fixed)

def legalPlan (n : ℕ) (w : Plan) := ∀ i, ∀ t ∈ w i, t < n
def chosen (s : Mask) := ((announced.find? fun a => survivors a.1 == s).getD (0,[])).2
def certified (n b : ℕ) (w : Word) (s : Mask) : Bool :=
  decide (paid (scheduled w) ≤ b) && decide (∀ i, ∀ t ∈ scheduled w i, t < n) && check n w s

def named (s : Mask) : Bool :=
  let w := chosen s
  decide (∀ i, i ∉ s → scheduled w i = ∅) && certified 234 8 w s
def namedTest : Prop := ∀ s ∈ (univ : Finset Label).powersetCard 4, named s = true
def allTest (n b : ℕ) (w : Word) : Prop := ∀ s : Mask, 4 ≤ s.card → certified n b w s = true

end VolumeII.Packed
