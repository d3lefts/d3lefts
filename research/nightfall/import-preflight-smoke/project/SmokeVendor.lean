import AaronsonAmbainis.Defs

namespace Nightfall.ImportPreflightSmoke

theorem vendor_flip_empty (x : AaronsonAmbainis.Cube (Fin 2)) :
    AaronsonAmbainis.flipSet x ∅ = x := by
  funext i
  simp [AaronsonAmbainis.flipSet]

end Nightfall.ImportPreflightSmoke
