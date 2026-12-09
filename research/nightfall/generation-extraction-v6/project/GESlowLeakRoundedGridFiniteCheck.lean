import Mathlib

namespace Nightfall.GEv6.InjectionLaw

/-- Exact natural arithmetic, clearing the positive denominators of the
reciprocal-grid coefficient. Nat subtraction is harmless only after the
separate positivity check. -/
def roundedGridTermDen (d i j : ℕ) : ℕ :=
  (max (i*i) (j*j) - min (i*i) (j*j))*d^3 - 2*i*i*j*j

def roundedGridOtherNodes (d i : ℕ) : List ℕ :=
  ((List.range d).map (·+1)).filter (· != i)

def roundedGridFiniteCheck (d i : ℕ) : Bool :=
  let js := roundedGridOtherNodes d i
  js.all (fun j => decide (0<roundedGridTermDen d i j)) &&
    decide ((js.map (fun j => j*j*d^3)).prod ≤
      2*(js.map (roundedGridTermDen d i)).prod)

def roundedGridDayCheck (v : ℕ) : Bool :=
  (List.range (v+2)).all (fun j => roundedGridFiniteCheck (v+2) (j+1))

def roundedGridShardCheck (b : ℕ) : Bool :=
  (List.range 10).all (fun a => roundedGridDayCheck (10*b+a))

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem rounded_grid_shard_0 : roundedGridShardCheck 0 = true := by rfl
private theorem rounded_grid_shard_1 : roundedGridShardCheck 1 = true := by rfl
private theorem rounded_grid_shard_2 : roundedGridShardCheck 2 = true := by rfl
private theorem rounded_grid_shard_3 : roundedGridShardCheck 3 = true := by rfl
private theorem rounded_grid_shard_4 : roundedGridShardCheck 4 = true := by rfl
private theorem rounded_grid_shard_5 : roundedGridShardCheck 5 = true := by rfl
private theorem rounded_grid_shard_6 : roundedGridShardCheck 6 = true := by rfl
private theorem rounded_grid_shard_7 : roundedGridShardCheck 7 = true := by rfl
private theorem rounded_grid_shard_8 : roundedGridShardCheck 8 = true := by rfl
private theorem rounded_grid_shard_9 : roundedGridShardCheck 9 = true := by rfl
private theorem rounded_grid_shard_10 : roundedGridShardCheck 10 = true := by rfl
private theorem rounded_grid_shard_11 : roundedGridShardCheck 11 = true := by rfl
private theorem rounded_grid_shard_12 : roundedGridShardCheck 12 = true := by rfl
private theorem rounded_grid_shard_13 : roundedGridShardCheck 13 = true := by rfl
private theorem rounded_grid_shard_14 : roundedGridShardCheck 14 = true := by rfl
private theorem rounded_grid_shard_15 : roundedGridShardCheck 15 = true := by rfl
private theorem rounded_grid_shard_16 : roundedGridShardCheck 16 = true := by rfl
private theorem rounded_grid_shard_17 : roundedGridShardCheck 17 = true := by rfl
private theorem rounded_grid_shard_18 : roundedGridShardCheck 18 = true := by rfl

private theorem rounded_grid_shard_checked (b : ℕ) (hb : b < 19) :
    roundedGridShardCheck b = true := by
  interval_cases b <;> first | exact rounded_grid_shard_0 | exact rounded_grid_shard_1 | exact rounded_grid_shard_2 | exact rounded_grid_shard_3 | exact rounded_grid_shard_4 | exact rounded_grid_shard_5 | exact rounded_grid_shard_6 | exact rounded_grid_shard_7 | exact rounded_grid_shard_8 | exact rounded_grid_shard_9 | exact rounded_grid_shard_10 | exact rounded_grid_shard_11 | exact rounded_grid_shard_12 | exact rounded_grid_shard_13 | exact rounded_grid_shard_14 | exact rounded_grid_shard_15 | exact rounded_grid_shard_16 | exact rounded_grid_shard_17 | exact rounded_grid_shard_18

theorem rounded_grid_finite_check :
    ∀ d : Fin 190, ∀ i : Fin (d.val+2),
      roundedGridFiniteCheck (d.val+2) (i.val+1)=true := by
  intro d i
  have hb : d.val / 10 < 19 := by omega
  have ha : d.val % 10 < 10 := Nat.mod_lt _ (by decide)
  have he : 10*(d.val / 10) + d.val % 10 = d.val := by omega
  have hs := rounded_grid_shard_checked (d.val / 10) hb
  unfold roundedGridShardCheck at hs
  have hd := (List.all_eq_true.mp hs) (d.val % 10) (List.mem_range.mpr ha)
  rw [he] at hd
  unfold roundedGridDayCheck at hd
  exact (List.all_eq_true.mp hd) i.val (List.mem_range.mpr i.isLt)

end Nightfall.GEv6.InjectionLaw
