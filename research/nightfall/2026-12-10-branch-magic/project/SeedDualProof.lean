import SeedDualStatements

namespace BranchMagic

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_dual_certificate : seedDualCertificate := by
  unfold seedDualCertificate
  decide

theorem seed_dual_generation : seedDualGeneration := by
  classical
  intro u hu
  refine ⟨fun i => ∑ j : Fin 22, u j * seedDecompCoeff j i, ?_⟩
  intro k
  have hmat := seed_dual_certificate.2.2
  have hsyn (i : Fin 7) :
      (∑ j : Fin 22, u j * seedBitVector 22 (seedWord (2^i.val)) j)=0 := by
    have he : seedSyndrome u i = 0 := congrFun hu i
    simpa [seedSyndrome,mul_comm] using he
  calc
    u k = ∑ j : Fin 22, u j * (if j=k then (1:ZMod 2) else 0) := by simp
    _ = ∑ j : Fin 22, u j * ((∑ i : Fin 15, seedDecompCoeff j i * seedDualGen i k) +
          ∑ i : Fin 7, seedBitVector 22 (seedWord (2^i.val)) j * seedInv i k) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← hmat j k]
    _ = (∑ i : Fin 15, (∑ j : Fin 22, u j * seedDecompCoeff j i) * seedDualGen i k) +
          ∑ i : Fin 7, (∑ j : Fin 22, u j * seedBitVector 22 (seedWord (2^i.val)) j) * seedInv i k := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      congr 1 <;> exact Finset.sum_comm
    _ = _ := by simp [hsyn]

end BranchMagic
