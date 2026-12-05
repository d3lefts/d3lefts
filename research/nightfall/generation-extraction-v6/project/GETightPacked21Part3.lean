import GETightPacked21Data

namespace Nightfall.GEv6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tight_packed_21_part3 (j : Fin 16) :
    tightRootBlock 21 (16 * 3 + j.val) = packedTight21Block (16 * 3 + j.val) := by
  fin_cases j <;> decide +kernel

end Nightfall.GEv6
