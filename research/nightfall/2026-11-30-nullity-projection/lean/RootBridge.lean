import Shift
import RootInfluence

namespace Nightfall.BinaryCharacterV1
open Finset
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact coefficient identification with the previously developed
scalar root-influence proof. The opposite Boolean sign convention
is handled explicitly; no new analytic hypothesis is introduced. -/
theorem v21_subpoly_eval (p : Poly I ℝ) (x : I → Bool) :
    Nightfall.TensorCharacterV21.subpoly univ p x =
      evaluate p (fun i => if x i then -1 else 1) := by
  classical
  simp only [Nightfall.TensorCharacterV21.subpoly, Finset.powerset_univ,
    AaronsonAmbainis.chi, evaluate, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem v21_root_eq (p : Poly I ℝ) (i : I) :
    Nightfall.TensorCharacterV21.walshRoot p i = rootInfluence p i := by
  simp [Nightfall.TensorCharacterV21.walshRoot,rootInfluence,influence,Real.norm_eq_abs,sq_abs]

theorem scalar_root_positive (p : Poly I ℝ) (d : ℕ) (B : ℝ) (hd : 0 < d)
    (hB : 0 < B) (hp : Degree d p) (hb : Bounded p B) :
    (∑ i,rootInfluence p i) ≤ D d*B := by
  have h := Nightfall.TensorCharacterV21.root_influence_sum p d B
    (by omega) hB hp (by
      intro x
      rw [v21_subpoly_eval]
      have hx : SignCube (fun i : I => if x i then (-1:ℝ) else 1) := by
        intro i
        cases h : x i <;> simp [h]
      simpa [Real.norm_eq_abs] using hb _ hx)
  simpa only [v21_root_eq,D] using h

/-- Includes the zero-bound endpoint without relying on a coefficient
uniqueness lemma or a strictly positive bound assumption. -/
theorem scalar_root_unconditional : ScalarRootClaim (I:=I) := by
  intro p d B hd hp hb
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb (fun _ => 1) (by intro i; simp))
  by_cases hpos : 0 < B
  · exact scalar_root_positive p d B hd hpos hp hb
  have hz : B=0 := le_antisymm (le_of_not_gt hpos) hB
  subst B
  have hD : 0 ≤ D d := by unfold D; positivity
  by_contra! hbad
  rw [mul_zero] at hbad
  let M := (∑ i,rootInfluence p i)/(D d+1)
  have hM : 0 < M := div_pos hbad (by linarith)
  have h := scalar_root_positive p d M hd hM hp (fun x hx => (hb x hx).trans hM.le)
  dsimp [M] at h
  have hden : 0 < D d+1 := by linarith
  have hh := (le_div_iff₀ hden).mp (show (∑ i,rootInfluence p i) ≤
      D d*(∑ i,rootInfluence p i)/(D d+1) from by simpa [mul_div_assoc] using h)
  nlinarith

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- All analytic premises of the scalar v1 query-risk claim are discharged
by exact prior proof sources and the new projection. Awaiting elaboration. -/
theorem scalar_observation (a : I → V) (d Q : ℕ) : ScalarClaim a d Q :=
  scalar_from_root a d Q scalar_root_unconditional

end
end Nightfall.BinaryCharacterV1
