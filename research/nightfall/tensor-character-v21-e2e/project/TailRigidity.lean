import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV12.TailRigidity
open Finset
set_option maxHeartbeats 10000000
theorem full_rank_tail_rigidity {B X Y K : Type*}
    [Fintype B] [Fintype X]
    (a : B → X → ZMod 2) (b : B → Y → ZMod 2)
    (t : B → K → ZMod 2) (M : X → Y → ZMod 2) (tau : K → ZMod 2)
    (htau : tau ≠ 0) (hb : ∀ i, b i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (hcard : Fintype.card B ≤ 4)
    (hrank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (fun y : Y => fun x : X => M x y))) = 4)
    (hfactor : ∀ x y k, (∑ i, a i x * b i y * t i k) = M x y * tau k) :
    Fintype.card B = 4 ∧ LinearIndependent (ZMod 2) a ∧ ∀ i, t i = tau := by
  classical
  have one_of_ne_zero (z : ZMod 2) (hz : z ≠ 0) : z = 1 := by
    fin_cases z
    · exact False.elim (hz rfl)
    · rfl
  have hnonzero (T : K → ZMod 2) (hT : T ≠ 0) : ∃ k, T k = 1 := by
    by_contra! h
    apply hT
    funext k
    by_contra hn
    exact h k (one_of_ne_zero _ hn)
  obtain ⟨k0,hk0⟩ := hnonzero tau htau
  have hspan : Submodule.span (ZMod 2) (Set.range (fun y : Y => fun x : X => M x y)) ≤
      Submodule.span (ZMod 2) (Set.range a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    have he : (fun x : X => M x y) = ∑ i, (b i y * t i k0) • a i := by
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      calc
        M x y = ∑ i, a i x * b i y * t i k0 := by simpa [hk0] using (hfactor x y k0).symm
        _ = _ := by apply Finset.sum_congr rfl; intro i _; ring
    change (fun x : X => M x y) ∈ Submodule.span (ZMod 2) (Set.range a)
    rw [he]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  have hle := Submodule.finrank_mono hspan
  rw [hrank] at hle
  have hupper : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range a)) ≤ Fintype.card B :=
    finrank_range_le_card a
  have hc : Fintype.card B = 4 := by omega
  have hli : LinearIndependent (ZMod 2) a :=
    linearIndependent_iff_card_le_finrank_span.mpr (by
      change Fintype.card B ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range a))
      omega)
  refine ⟨hc,hli,fun i => ?_⟩
  have hby : ∃ y, b i y = 1 := by
    by_contra! h
    apply hb i
    funext y
    by_contra hn
    exact h y (one_of_ne_zero _ hn)
  obtain ⟨y,hy⟩ := hby
  have hcoeff (k : K) : b i y * t i k = (b i y * t i k0) * tau k := by
    apply hli.eq_coords_of_eq (f := fun j => b j y * t j k)
      (g := fun j => (b j y * t j k0) * tau k) ?_ i
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _ = ∑ j, a j x * b j y * t j k := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = M x y * tau k := hfactor x y k
      _ = (∑ j, a j x * b j y * t j k0) * tau k := by
        rw [hfactor x y k0,hk0,mul_one]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have htail (k : K) : t i k = t i k0 * tau k := by simpa [hy] using hcoeff k
  have hn : t i k0 ≠ 0 := by
    intro hz
    apply ht i
    funext k
    simp [htail k,hz]
  funext k
  simpa [one_of_ne_zero _ hn] using htail k

end Nightfall.TensorCharacterV12.TailRigidity
