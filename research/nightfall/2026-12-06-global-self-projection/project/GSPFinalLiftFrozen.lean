import GSPFinalLiftInformation

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GSP.Examples Nightfall.GEv6 Nightfall.GSP.Information
open Nightfall.GSP.AffineInformation Nightfall.GSP.Relabel
noncomputable section
def Frozen_lifted_wyner_53 : Prop :=
  ∀ {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (k n d : ℕ),
    let V := Fin n→K
    let W := LocalLift (Fin (d-1)) V
    conditionalWyner
      (fun x : Sum (Fin 3) (Fin k)→W=>cancelLabel (publicState (cancelPack x)))
      (uniform (Sum (Fin 3) (Fin k)→W)) = Real.log (Fintype.card V)

def Frozen_lifted_symbol_costs : Prop :=
  ∀ (k n d : ℕ) (hk : 1≤k) (hn : 1≤n) (hd : 2≤d),
    (k+3)*(d*n)=d*((k+3)*n) ∧
    (k+3)*n-3*n=k*n ∧
    (k+3)*n<(k+3)*(d*n)

end
end Nightfall.GSP.Manuscript
