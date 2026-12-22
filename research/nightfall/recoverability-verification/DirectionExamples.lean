import Nightfall
open Nightfall.Recoverability
-- Empty equation system, a sign witness separates the two coordinates.
#guard checkLaurentDirection (I := Fin 2) (J := Fin 0) (B := Fin 0)
  (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun b => Fin.elim0 b) 0 1
-- x₀/x₁=1 forces equality.
#guard !(checkLaurentDirection (I := Fin 2) (J := Fin 1) (B := Fin 1)
  (fun _ i => if i = 0 then 1 else -1) (fun _ => 1) (fun _ _ => 1) 0 1)
-- x₀/x₁=-1 forces distinct signs.
#guard checkLaurentDirection (I := Fin 2) (J := Fin 1) (B := Fin 1)
  (fun _ i => if i = 0 then 1 else -1) (fun _ => -1) (fun _ _ => 1) 0 1
