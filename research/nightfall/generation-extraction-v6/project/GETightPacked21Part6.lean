import GETightPacked21Data

namespace Nightfall.GEv6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tight_packed_21_part6 (j : Fin 16) :
    tightRootBlock 21 (16 * 6 + j.val) = packedTight21Block (16 * 6 + j.val) := by
  fin_cases j <;> decide +kernel

end Nightfall.GEv6
