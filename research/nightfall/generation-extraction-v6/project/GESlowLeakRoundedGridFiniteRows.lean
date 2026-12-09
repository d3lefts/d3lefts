import GESlowLeakRoundedGridRows0
import GESlowLeakRoundedGridRows1
import GESlowLeakRoundedGridRows2
import GESlowLeakRoundedGridRows3
import GESlowLeakRoundedGridRows4
import GESlowLeakRoundedGridRows5
import GESlowLeakRoundedGridRows6
import GESlowLeakRoundedGridRows7
namespace Nightfall.GEv6.InjectionLaw

set_option maxHeartbeats 5000000 in
private theorem rounded_grid_day_checked (d : ℕ) (hd : d < 62) :
    roundedGridDayCheck d = true := by
  interval_cases d
  · exact roundedGridRow0
  · exact roundedGridRow1
  · exact roundedGridRow2
  · exact roundedGridRow3
  · exact roundedGridRow4
  · exact roundedGridRow5
  · exact roundedGridRow6
  · exact roundedGridRow7
  · exact roundedGridRow8
  · exact roundedGridRow9
  · exact roundedGridRow10
  · exact roundedGridRow11
  · exact roundedGridRow12
  · exact roundedGridRow13
  · exact roundedGridRow14
  · exact roundedGridRow15
  · exact roundedGridRow16
  · exact roundedGridRow17
  · exact roundedGridRow18
  · exact roundedGridRow19
  · exact roundedGridRow20
  · exact roundedGridRow21
  · exact roundedGridRow22
  · exact roundedGridRow23
  · exact roundedGridRow24
  · exact roundedGridRow25
  · exact roundedGridRow26
  · exact roundedGridRow27
  · exact roundedGridRow28
  · exact roundedGridRow29
  · exact roundedGridRow30
  · exact roundedGridRow31
  · exact roundedGridRow32
  · exact roundedGridRow33
  · exact roundedGridRow34
  · exact roundedGridRow35
  · exact roundedGridRow36
  · exact roundedGridRow37
  · exact roundedGridRow38
  · exact roundedGridRow39
  · exact roundedGridRow40
  · exact roundedGridRow41
  · exact roundedGridRow42
  · exact roundedGridRow43
  · exact roundedGridRow44
  · exact roundedGridRow45
  · exact roundedGridRow46
  · exact roundedGridRow47
  · exact roundedGridRow48
  · exact roundedGridRow49
  · exact roundedGridRow50
  · exact roundedGridRow51
  · exact roundedGridRow52
  · exact roundedGridRow53
  · exact roundedGridRow54
  · exact roundedGridRow55
  · exact roundedGridRow56
  · exact roundedGridRow57
  · exact roundedGridRow58
  · exact roundedGridRow59
  · exact roundedGridRow60
  · exact rounded_grid_last_day

/-- Every rounded coefficient denominator and exact product test in the
finite range, using a separate kernel computation for each row. -/
theorem rounded_grid_finite_rows :
    ∀ d : Fin 62, ∀ i : Fin (d.val+2),
      roundedGridFiniteCheck (d.val+2) (i.val+1)=true := by
  intro d i
  have h := rounded_grid_day_checked d.val d.isLt
  unfold roundedGridDayCheck at h
  exact (List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt)

end Nightfall.GEv6.InjectionLaw
