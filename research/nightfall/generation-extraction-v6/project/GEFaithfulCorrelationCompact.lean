import GEFaithfulCorrelation
import GEQuadraticSphere
import Mathlib

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1000000
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev Sq (I : Type*) := Matrix I I ℂ

def localLeft (X : Sq I) : Sq (I × J) := X ⊗ₖ (1 : Sq J)
def localRight (Y : Sq J) : Sq (I × J) := (1 : Sq I) ⊗ₖ Y

theorem continuous_localLeft : Continuous (localLeft (I:=I) (J:=J)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [localLeft, Matrix.kronecker_apply, Matrix.kroneckerMap_apply]
  fun_prop

theorem continuous_localRight : Continuous (localRight (I:=I) (J:=J)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [localRight, Matrix.kronecker_apply, Matrix.kroneckerMap_apply]
  fun_prop

theorem continuous_trace_pair (ρ : Sq I) :
    Continuous (fun x : Sq I × Sq I => tracePair ρ x.1 x.2) := by
  simp only [tracePair, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]
  fun_prop

theorem trace_pair_smul (ρ A B : Sq I) (a b : ℂ) :
    tracePair ρ (a • A) (b • B) = (star a * b) * tracePair ρ A B := by
  simp [tracePair, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, mul_assoc, mul_left_comm]

theorem trace_pair_real (ρ A : Sq I) (hr : ρ.IsHermitian) :
    ((tracePair ρ A A).re : ℂ) = tracePair ρ A A := by
  have h := congrArg Complex.im (trace_pair_swap hr A A)
  have hz : (tracePair ρ A A).im = 0 := by
    simp at h
    linarith
  apply Complex.ext <;> simp [hz]

theorem localLeft_injective [Nonempty J] : Function.Injective (localLeft (I:=I) (J:=J)) := by
  intro X Y h
  let j₀ : J := Classical.choice inferInstance
  ext a b
  have e := congrArg (fun z : Sq (I × J) => z (a,j₀) (b,j₀)) h
  simpa [localLeft, Matrix.kronecker_apply] using e

theorem localRight_injective [Nonempty I] : Function.Injective (localRight (I:=I) (J:=J)) := by
  intro X Y h
  let i₀ : I := Classical.choice inferInstance
  ext a b
  have e := congrArg (fun z : Sq (I × J) => z (i₀,a) (i₀,b)) h
  simpa [localRight, Matrix.kronecker_apply] using e

def localEnergy {D : Type*} (ρ : Sq I) (L : Sq D → Sq I) (x : Sq D) : ℝ :=
  (tracePair ρ (L x) (L x)).re

theorem local_energy_continuous {D : Type*} (ρ : Sq I) (L : Sq D → Sq I)
    (hL : Continuous L) : Continuous (localEnergy ρ L) := by
  have hdiag : Continuous (fun x : Sq D => (L x, L x)) := hL.prodMk hL
  let pair : Sq I × Sq I → ℂ := fun y => tracePair ρ y.1 y.2
  let diag : Sq D → Sq I × Sq I := fun x => (L x, L x)
  have hp : Continuous pair := continuous_trace_pair (I := I) ρ
  have hd : Continuous diag := hdiag
  have hpair : Continuous (pair ∘ diag) := hp.comp hd
  change Continuous ((fun z : ℂ => z.re) ∘ (pair ∘ diag))
  exact Complex.continuous_re.comp hpair

theorem local_energy_positive {D : Type*} (ρ : Sq I) (hr : ρ.PosDef)
    (L : Sq D → Sq I) (hi : Function.Injective L) (hz : L 0 = 0)
    (x : Sq D) (hx : x ≠ 0) : 0 < localEnergy ρ L x := by
  have hne : L x ≠ 0 := fun e => hx (hi (e.trans hz.symm))
  exact faithful_pair_positive hr hne

theorem local_energy_scale {D : Type*} (ρ : Sq I) (L : Sq D → Sq I)
    (hs : ∀ (r : ℝ) x, L (r • x) = (r : ℂ) • L x)
    (r : ℝ) (x : Sq D) : localEnergy ρ L (r • x) = r^2 * localEnergy ρ L x := by
  unfold localEnergy
  rw [hs r x, trace_pair_smul ρ (L x) (L x) (r : ℂ) (r : ℂ)]
  simp [Complex.mul_re, pow_two]

theorem faithful_local_energy_compact
    {D : Type*} [Fintype D] [DecidableEq D] (ρ : Sq I) (hr : ρ.PosDef)
    (L : Sq D → Sq I) (hL : Continuous L) (hi : Function.Injective L)
    (hz : L 0 = 0) (hs : ∀ (r : ℝ) x, L (r • x) = (r : ℂ) • L x) :
    IsCompact {x | (tracePair ρ (L x) (L x)).re = 1} :=
  @quadratic_level_compact (D → D → ℂ) inferInstance inferInstance inferInstance
    (localEnergy ρ L) (local_energy_continuous ρ L hL)
    (local_energy_positive ρ hr L hi hz) (local_energy_scale ρ L hs)

theorem local_left_energy_compact [Nonempty J] (ρ : Sq (I × J)) (hr : ρ.PosDef) :
    IsCompact {x : Sq I | (tracePair ρ (localLeft (J:=J) x) (localLeft (J:=J) x)).re = 1} := by
  apply faithful_local_energy_compact ρ hr _ continuous_localLeft localLeft_injective
  · simp [localLeft, Matrix.zero_kronecker]
  · intro r x
    change localLeft ((r : ℂ) • x) = (r : ℂ) • localLeft x
    exact Matrix.smul_kronecker (r : ℂ) x (1 : Sq J)

theorem local_right_energy_compact [Nonempty I] (ρ : Sq (I × J)) (hr : ρ.PosDef) :
    IsCompact {y : Sq J | (tracePair ρ (localRight (I:=I) y) (localRight (I:=I) y)).re = 1} := by
  apply faithful_local_energy_compact ρ hr _ continuous_localRight localRight_injective
  · simp [localRight, Matrix.kronecker_zero]
  · intro r x
    change localRight ((r : ℂ) • x) = (r : ℂ) • localRight x
    exact Matrix.kronecker_smul (r : ℂ) (1 : Sq I) x

theorem exists_unit_phase (z : ℂ) :
    ∃ c : ℂ, star c * c = 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · let m : ℂ := (‖z‖ : ℂ)
    have hm : m ≠ 0 := by
      dsimp [m]
      exact_mod_cast norm_ne_zero_iff.mpr hz
    have hmstar : star m = m := by simp [m]
    have he : star z * z = m * m := by
      rw [mul_comm (star z) z]
      change z * (starRingEnd ℂ) z = m * m
      rw [Complex.mul_conj, ← Complex.norm_mul_self_eq_normSq]
      simp [m]
    refine ⟨star z / m, ?_, ?_⟩
    · have hfix : star (star z / m) = z / m := by
        change (starRingEnd ℂ) (star z / m) = _
        rw [map_div₀]
        change star (star z) / star m = _
        rw [star_star, hmstar]
      rw [hfix, div_mul_div_comm, mul_comm z (star z), he]
      exact div_self (mul_ne_zero hm hm)
    · rw [div_mul_eq_mul_div, he, mul_div_cancel_right₀ _ hm]

end
end Nightfall.GEv6.FullRank
