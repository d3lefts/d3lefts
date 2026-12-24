import RCR4Statements
import RCGentle
import RCTor
import RCExtra

/-! # Proofs of the second list -/

namespace Nightfall.RealCond

theorem gentleSeparation : claimGentle := by
  intro n _ _ P R S hPh hP hR hS hRP ε hd hε
  exact gentle_separation hPh hP hR hS hRP hd hε

theorem defectTor : claimTor := by
  intro R _ H I J
  exact defect_equiv_tor_coker H I J

theorem pointMass : claimPointMass := by
  intro σ ι _ _ _ _ Φ W r hr hd κ κ' _ _ p x q z hp _ hx hq _ hz h
  exact second_moment_point_mass _ _ (codeQuot_inter_zero Φ W hr hd) p x q z hp hx hq hz h

theorem obstructionDimension : claimObstructionDimension := by
  intro K X V _ _ _ φ A B hA hB
  exact obstruction_finrank φ hA hB

end Nightfall.RealCond
