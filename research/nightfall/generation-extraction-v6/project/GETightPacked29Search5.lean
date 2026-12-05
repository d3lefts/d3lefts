import GETightPacked29SearchData

namespace Nightfall.GEv6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tight_search_29_part5 (j : Fin 16) :
    (packedTight29Block (16 * 5 + j.val)).all packedTight29BranchCheck = true := by
  fin_cases j <;> decide +kernel

end Nightfall.GEv6
