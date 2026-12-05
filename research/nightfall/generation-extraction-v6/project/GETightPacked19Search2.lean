import GETightPacked19SearchData

namespace Nightfall.GEv6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tight_search_19_part2 (j : Fin 16) :
    (packedTight19Block (16 * 2 + j.val)).all packedTight19BranchCheck = true := by
  fin_cases j <;> decide +kernel

end Nightfall.GEv6
