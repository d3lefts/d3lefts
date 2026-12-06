import GEKeyProductCoordinates
import GEKeyBornCopies
import GEKeyBornEvent
import GEKeySiteBasis

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped Kronecker
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The trace-one and product-coordinate modules use the same copy
permutation. Their distinct constructions agree as equivalences. -/
theorem key_copy_reindex_compatibility (n : ℕ) :
    gramSplitSiteEquiv (I:=I) (J:=J) n = splitSiteEquiv (I:=I) (J:=J) n := by
  apply Equiv.ext
  intro x
  rfl
end
end Nightfall.GEv6.FullRank
