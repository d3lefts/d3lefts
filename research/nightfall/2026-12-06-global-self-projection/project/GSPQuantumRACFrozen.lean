import GSPQuantumRACTree

namespace Nightfall.GSP.QuantumRAC
open Nightfall.GSP.Fano

def Frozen_quantum_product_access : Prop :=
  ∀ {A : Type} [Fintype A] [Nonempty A]
    (hq : 2≤Fintype.card A) {d n : ℕ} (hd : 0<d)
    (ρ : (Fin n → A) → Density d) (E : Fin n → Measurement A d) (ε : ℝ)
    (hε : ε≤1-(Fintype.card A:ℝ)⁻¹)
    (herr : ∀ i,1-avgReal (fun u=>born (ρ u) (E i) (u i))≤ε),
    (n:ℝ)*(Real.log (Fintype.card A)-fanoTerm (Fintype.card A) ε)≤Real.log d

end Nightfall.GSP.QuantumRAC
