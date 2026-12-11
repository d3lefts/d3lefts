import SeedVisibilityStatements

namespace BranchMagic

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_visibility_upper : seedVisibilityUpper := by
  unfold seedVisibilityUpper
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_radius_lower : seedRadiusLower := by
  unfold seedRadiusLower
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_visible_span : seedVisibleSpan := by
  unfold seedVisibleSpan
  decide

end BranchMagic
