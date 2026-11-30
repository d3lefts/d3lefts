import BoundedTerminal
import LowerTerminal5

set_option autoImplicit false
namespace Nightfall.Shuffle

theorem N5_exact : ExactThreshold 5 31 :=
  bounded_exact_from_adjacent (by decide) N5_bounded N5_lower

#print axioms N5_exact
end Nightfall.Shuffle
