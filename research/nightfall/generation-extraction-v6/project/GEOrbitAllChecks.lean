import GEOrbitWitnessCore
namespace Nightfall.GEv6
/-! Exhaustive local checks on all 65,536 masks, split into 1024
64-mask blocks. Kernel decide, not native_decide or an external axiom.
Each block statement is independently reducible. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_0 (h : Fin 32) : orbitBlockCheck (0 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_1 (h : Fin 32) : orbitBlockCheck (32 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_2 (h : Fin 32) : orbitBlockCheck (64 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_3 (h : Fin 32) : orbitBlockCheck (96 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_4 (h : Fin 32) : orbitBlockCheck (128 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_5 (h : Fin 32) : orbitBlockCheck (160 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_6 (h : Fin 32) : orbitBlockCheck (192 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_7 (h : Fin 32) : orbitBlockCheck (224 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_8 (h : Fin 32) : orbitBlockCheck (256 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_9 (h : Fin 32) : orbitBlockCheck (288 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_10 (h : Fin 32) : orbitBlockCheck (320 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_11 (h : Fin 32) : orbitBlockCheck (352 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_12 (h : Fin 32) : orbitBlockCheck (384 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_13 (h : Fin 32) : orbitBlockCheck (416 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_14 (h : Fin 32) : orbitBlockCheck (448 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_15 (h : Fin 32) : orbitBlockCheck (480 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_16 (h : Fin 32) : orbitBlockCheck (512 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_17 (h : Fin 32) : orbitBlockCheck (544 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_18 (h : Fin 32) : orbitBlockCheck (576 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_19 (h : Fin 32) : orbitBlockCheck (608 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_20 (h : Fin 32) : orbitBlockCheck (640 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_21 (h : Fin 32) : orbitBlockCheck (672 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_22 (h : Fin 32) : orbitBlockCheck (704 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_23 (h : Fin 32) : orbitBlockCheck (736 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_24 (h : Fin 32) : orbitBlockCheck (768 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_25 (h : Fin 32) : orbitBlockCheck (800 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_26 (h : Fin 32) : orbitBlockCheck (832 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_27 (h : Fin 32) : orbitBlockCheck (864 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_28 (h : Fin 32) : orbitBlockCheck (896 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_29 (h : Fin 32) : orbitBlockCheck (928 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_30 (h : Fin 32) : orbitBlockCheck (960 + h.val) = true := by
  fin_cases h <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_31 (h : Fin 32) : orbitBlockCheck (992 + h.val) = true := by
  fin_cases h <;> decide

theorem orbit_all_blocks (h : Fin 1024) : orbitBlockCheck h.val = true := by
  have hlo : h.val % 32 < 32 := Nat.mod_lt _ (by decide)
  let l : Fin 32 := ⟨h.val % 32,hlo⟩
  have hh : h.val / 32 < 32 := by omega
  let g : Fin 32 := ⟨h.val / 32,hh⟩
  have he : h.val = 32*g.val + l.val := by
    dsimp [g,l]
    omega
  rw [he]
  fin_cases g
  · exact orbit_blocks_0 l
  · exact orbit_blocks_1 l
  · exact orbit_blocks_2 l
  · exact orbit_blocks_3 l
  · exact orbit_blocks_4 l
  · exact orbit_blocks_5 l
  · exact orbit_blocks_6 l
  · exact orbit_blocks_7 l
  · exact orbit_blocks_8 l
  · exact orbit_blocks_9 l
  · exact orbit_blocks_10 l
  · exact orbit_blocks_11 l
  · exact orbit_blocks_12 l
  · exact orbit_blocks_13 l
  · exact orbit_blocks_14 l
  · exact orbit_blocks_15 l
  · exact orbit_blocks_16 l
  · exact orbit_blocks_17 l
  · exact orbit_blocks_18 l
  · exact orbit_blocks_19 l
  · exact orbit_blocks_20 l
  · exact orbit_blocks_21 l
  · exact orbit_blocks_22 l
  · exact orbit_blocks_23 l
  · exact orbit_blocks_24 l
  · exact orbit_blocks_25 l
  · exact orbit_blocks_26 l
  · exact orbit_blocks_27 l
  · exact orbit_blocks_28 l
  · exact orbit_blocks_29 l
  · exact orbit_blocks_30 l
  · exact orbit_blocks_31 l
theorem orbit_all_masks (x : BitVec 16) : orbitLocalCheck x = true := by
  have hx : x.toNat < 65536 := x.isLt
  let h : Fin 1024 := ⟨x.toNat / 64, by omega⟩
  have hl : x.toNat % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have H := orbit_all_blocks h
  unfold orbitBlockCheck at H
  have he := List.all_eq_true.mp H (x.toNat % 64) hl
  have hval : 64*h.val + x.toNat % 64 = x.toNat := by
    dsimp [h]; omega
  rw [hval] at he
  simpa using he
end Nightfall.GEv6
