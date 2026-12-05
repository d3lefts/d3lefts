import GETightPacked21SearchData

namespace Nightfall.GEv6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tight_search_21_part3 (j : Fin 16) :
    (packedTight21Block (16 * 3 + j.val)).all packedTight21BranchCheck = true := by
  fin_cases j <;> decide +kernel

end Nightfall.GEv6
