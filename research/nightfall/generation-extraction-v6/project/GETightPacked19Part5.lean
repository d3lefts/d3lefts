import GETightPacked19Data

namespace Nightfall.GEv6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tight_packed_19_part5 (j : Fin 16) :
    tightRootBlock 19 (16 * 5 + j.val) = packedTight19Block (16 * 5 + j.val) := by
  fin_cases j <;> decide +kernel

end Nightfall.GEv6
