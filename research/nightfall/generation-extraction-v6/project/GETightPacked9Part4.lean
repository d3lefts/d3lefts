import GETightPacked9Data

namespace Nightfall.GEv6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tight_packed_9_part4 (j : Fin 16) :
    tightRootBlock 9 (16 * 4 + j.val) = packedTight9Block (16 * 4 + j.val) := by
  fin_cases j <;> decide +kernel

end Nightfall.GEv6
