import GETightOrbitReduction

namespace Nightfall.GEv6
open Finset

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tight_root_29 : xorExcludes 6 (nextXorCandidates tightMaskList (orbitRepresentative 29)) = true := by decide

end Nightfall.GEv6
