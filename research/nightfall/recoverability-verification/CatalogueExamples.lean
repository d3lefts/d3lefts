import Nightfall.VerifiedCatalogue
open Nightfall.Recoverability

-- No equations: every support is a free rational kernel. Two
-- ambient coordinate generators, restricted to U, span it.
def emptyData (L : PhaseTemplate (Fin 0) signedRoots) : SupportKernelData (D := Fin 1) L where
  n _ := 2
  b _U k i := if k = (match i.val with | Sum.inl _ => 0 | Sum.inr _ => 1) then 1 else 0
  c _U k i := if k = (match i.val with | Sum.inl _ => 0 | Sum.inr _ => 1) then 1 else 0
  d _ _ _ := 0

-- A deliberately incomplete kernel decomposition.
def incompleteData (L : PhaseTemplate (Fin 0) signedRoots) : SupportKernelData (D := Fin 1) L where
  n _ := 0
  b _ k _ := Fin.elim0 k
  c _ k _ := Fin.elim0 k
  d _ _ _ := 0

def emptyExponents : Fin 0 → (Fin 1 ⊕ Fin 1) → ℕ := Fin.elim0
def emptyCoefficients : Fin 1 → Fin 0 → ℚ := fun _ => Fin.elim0

#guard verifiedCatalogue emptyExponents emptyCoefficients emptyData = some true
#guard verifiedCatalogue emptyExponents emptyCoefficients incompleteData = none

-- In an empty coordinate space no off-diagonal pair exists.
def zeroData (L : PhaseTemplate (Fin 0) signedRoots) : SupportKernelData (D := Fin 0) L where
  n _ := 0
  b _ k _ := Fin.elim0 k
  c _ k _ := Fin.elim0 k
  d _ _ _ := 0

#guard verifiedCatalogue (D := Fin 0) (fun (i : Fin 0) => Fin.elim0 i)
  emptyCoefficients zeroData = some false
