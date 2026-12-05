import GETightPacked19Data

namespace Nightfall.GEv6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tight_packed_19_part6 (j : Fin 16) :
    tightRootBlock 19 (16 * 6 + j.val) = packedTight19Block (16 * 6 + j.val) := by
  fin_cases j <;> decide +kernel

end Nightfall.GEv6
