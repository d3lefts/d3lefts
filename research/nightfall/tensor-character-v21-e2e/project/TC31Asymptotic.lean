import TC31Growth
import Mathlib.Data.Nat.Choose.Bounds

namespace Nightfall.TC31
open Finset
open Nightfall.TC21
open Nightfall.TensorCharacterV12.Wave4 (Coord prefixTensor)
open Nightfall.TensorCharacterV21 (F2)
noncomputable section
set_option maxHeartbeats 30000000

theorem choose_polynomial_lower (k L : ℕ) (hL : 2*k≤L) :
    (1 / ((2:ℝ)^k*(k.factorial:ℝ)))*(L:ℝ)^k≤(L.choose k:ℝ) := by
  have hk : k≤L+1 := by omega
  have hh : (L:ℝ)/2≤((L+1-k:ℕ):ℝ) := by
    rw [Nat.cast_sub hk,Nat.cast_add,Nat.cast_one]
    have h : (2:ℝ)*k≤L := by exact_mod_cast hL
    linarith
  have hpow := pow_le_pow_left₀ (by positivity : 0≤(L:ℝ)/2) hh k
  have hfac : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  calc
    _ = ((L:ℝ)/2)^k/(k.factorial:ℝ) := by
      rw [div_pow]
      field_simp
    _ ≤ ((L+1-k:ℕ):ℝ)^k/(k.factorial:ℝ) :=
      div_le_div_of_nonneg_right hpow hfac.le
    _ ≤ _ := Nat.pow_le_choose k L

theorem fiberMaximum_upper {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j,f i j≠0) (hinj : Function.Injective (prefixTensor f L))
    (hK : 1≤Fintype.card K) (d : ℕ) (hd : 1≤d) :
    fiberMaximum (prefixTensor f L) d≤B31 L (Qn K) d := by
  unfold fiberMaximum
  apply Finset.sup_le
  intro z _
  exact primitive_fiber_sharp f L hb hinj hK d hd z

theorem full_fiber_two_sided {K : Type*} [Fintype K] [DecidableEq K]
    (k0 k1 : K) (hne : k0≠k1) (d : ℕ) (hd : 1≤d) :
    ∃ c C : ℝ,0<c ∧ 0≤C ∧ ∀ L : ℕ,1≤L → 2*(d-1)≤L →
      c*(L:ℝ)^(d-1)≤(fiberMaximum (prefixTensor (fullFactors L k0) L) d:ℝ) ∧
      (fiberMaximum (prefixTensor (fullFactors L k0) L) d:ℝ)≤C*(L:ℝ)^(d-1) := by
  classical
  obtain ⟨C,hC,hup⟩ := B31_poly (Qn K) d hd
  let c : ℝ := 1/((2:ℝ)^(d-1)*((d-1).factorial:ℝ))
  have hK : 1≤Fintype.card K := Fintype.card_pos_iff.mpr ⟨k0⟩
  refine ⟨c,C,by dsimp [c]; positivity,hC,?_⟩
  intro L hL h2
  constructor
  · have h := actual_full_fiber_lower L k0 k1 hne d hd
    have hm := fiber_le_maximum (prefixTensor (fullFactors L k0) L) d
      (prefixTensor (fullFactors L k0) L (fun _ : Fin L => e01 k0 k1))
    exact (choose_polynomial_lower (d-1) L h2).trans (by exact_mod_cast h.trans hm)
  · have h := fiberMaximum_upper (fullFactors L k0) L
      (fullFactors_nonzero L k0) (full_prefix_injective L k0) hK d hd
    exact (Nat.cast_le.mpr h).trans (hup L hL)

end
end Nightfall.TC31
#print axioms Nightfall.TC31.full_fiber_two_sided
