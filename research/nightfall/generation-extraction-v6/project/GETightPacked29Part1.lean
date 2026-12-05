import GETightPacked29Data

namespace Nightfall.GEv6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tight_packed_29_part1 (j : Fin 16) :
    tightRootBlock 29 (16 * 1 + j.val) = packedTight29Block (16 * 1 + j.val) := by
  fin_cases j <;> decide +kernel

end Nightfall.GEv6
