import GEOrbitBlocks0
import GEOrbitBlocks1
import GEOrbitBlocks2
import GEOrbitBlocks3
import GEOrbitBlocks4
import GEOrbitBlocks5
import GEOrbitBlocks6
import GEOrbitBlocks7
namespace Nightfall.GEv6

/-- Case split on a free index, not a let-bound dependent term. -/
set_option maxHeartbeats 0 in
theorem orbit_block_groups (g l : Fin 32) :
    orbitBlockCheck (32*g.val + l.val) = true := by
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

set_option maxHeartbeats 0 in
theorem orbit_all_blocks (h : Fin 1024) : orbitBlockCheck h.val = true := by
  let l : Fin 32 := ⟨h.val % 32,Nat.mod_lt _ (by decide)⟩
  let g : Fin 32 := ⟨h.val / 32,by omega⟩
  have he : h.val = 32*g.val + l.val := by
    dsimp [g,l]
    omega
  rw [he]
  exact orbit_block_groups g l

set_option maxHeartbeats 0 in
theorem orbit_all_masks (x : BitVec 16) : orbitLocalCheck x = true := by
  have hx : x.toNat < 65536 := x.isLt
  let h : Fin 1024 := ⟨x.toNat / 64, by omega⟩
  have hl : x.toNat % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have H := orbit_all_blocks h
  change (List.range 64).all (fun l => orbitLocalCheck (BitVec.ofNat 16 (64*h.val+l))) = true at H
  have he := List.all_eq_true.mp H (x.toNat % 64) hl
  have hval : 64*h.val + x.toNat % 64 = x.toNat := by
    dsimp [h]; omega
  change orbitLocalCheck (BitVec.ofNat 16 (64*h.val+x.toNat%64)) = true at he
  rw [hval,BitVec.ofNat_toNat] at he
  exact he

end Nightfall.GEv6
