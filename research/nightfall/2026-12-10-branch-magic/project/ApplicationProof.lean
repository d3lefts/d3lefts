import ApplicationStatements
import ExtendedProof

namespace BranchMagic

theorem code_wyner_dimension : codeWynerDimension := by
  intro I instI instD C instC hC
  exact Nightfall.GSP.StaticCode.code_wyner_dimension C hC

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_t_witness : seedTWitness := by
  unfold seedTWitness
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steane_access : steaneAccess := by
  unfold steaneAccess
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steane_equal_counts : steaneEqualCounts := by
  unfold steaneEqualCounts
  decide

end BranchMagic
