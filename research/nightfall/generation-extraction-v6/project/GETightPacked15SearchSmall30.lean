import GETightPacked15SearchData

namespace Nightfall.GEv6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tight_search_15_small30 (j : Fin 4) :
    (packedTight15Block (4 * 30 + j.val)).all packedTight15BranchCheck = true := by
  fin_cases j <;> decide +kernel

end Nightfall.GEv6
