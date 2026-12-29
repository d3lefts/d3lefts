import VolumeII.Accept
import VolumeII.Verify1
import VolumeII.Verify2
import VolumeII.Verify3
import VolumeII.Verify4
namespace VolumeII.Bench

theorem one_label : Metrics 1 2 1 1 :=
  conclude Bench1.source Bench1.setup Bench1.depth Bench1.instances Bench1.separate
    Bench1.forcedPairs Bench1.completePlan (adversary Bench1.hard)

theorem two_labels : Metrics 2 5 3 3 :=
  conclude Bench2.source Bench2.setup Bench2.depth Bench2.instances Bench2.separate
    Bench2.forcedPairs Bench2.completePlan (adversary Bench2.hard)

theorem three_labels : Metrics 3 36 8 6 :=
  conclude Bench3.source Bench3.setup Bench3.depth Bench3.instances Bench3.separate
    Bench3.forcedPairs Bench3.completePlan (capacity Bench3.separate Bench3.setup.2.2.2.2)

theorem four_labels : Metrics 4 989 20 13 :=
  conclude Bench4.source Bench4.setup Bench4.depth Bench4.instances Bench4.separate
    Bench4.forcedPairs Bench4.completePlan (adversary Bench4.hard)

end VolumeII.Bench
