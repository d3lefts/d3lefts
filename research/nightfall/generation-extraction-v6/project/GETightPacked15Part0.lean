import GETightPacked15Data

namespace Nightfall.GEv6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tight_packed_15_part0 (j : Fin 16) :
    tightRootBlock 15 (16 * 0 + j.val) = packedTight15Block (16 * 0 + j.val) := by
  fin_cases j <;> decide +kernel

end Nightfall.GEv6
