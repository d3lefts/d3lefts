import VolumeII.Law0
import VolumeII.Law1
import VolumeII.Law2
import VolumeII.Law3
import VolumeII.Radii
namespace VolumeII.ExactRisk
open Supply
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

def computed : Table :=
  #[(masks.map (variance 0)).toArray, (masks.map (variance 1)).toArray,
    (masks.map (variance 2)).toArray, (masks.map (variance 3)).toArray]

def recorded : Table := #[reference0.toArray,reference1.toArray,reference2.toArray,reference3.toArray]

theorem exact_table : computed = recorded := by
  rw [computed,version0,version1,version2,version3];rfl

theorem qualification : criteriaOn computed = true := by
  rw [exact_table];decide +kernel

theorem thresholds : radiiOn computed = true := by
  rw [exact_table];decide +kernel
end VolumeII.ExactRisk
