import Nightfall.Core
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith

namespace Nightfall.Recoverability

/-- One-coordinate edit projection of xy=1. -/
def hyperbolaEdit {K : Type*} [Field K] (z : K × K) : Prop :=
  ∃ w : K × K, w.1*w.2=1 ∧ (w.1=z.1 ∨ w.2=z.2)

theorem hyperbola_edit_iff {K : Type*} [Field K] (z : K × K) :
    hyperbolaEdit z ↔ z.1 ≠ 0 ∨ z.2 ≠ 0 := by
  constructor
  · rintro ⟨w,hw,h1|h2⟩
    · left
      intro hz
      rw [h1,hz,zero_mul] at hw
      exact zero_ne_one hw
    · right
      intro hz
      rw [h2,hz,mul_zero] at hw
      exact zero_ne_one hw
  · rintro (hx|hy)
    · exact ⟨(z.1,z.1⁻¹),mul_inv_cancel₀ hx,Or.inl rfl⟩
    · exact ⟨(z.2⁻¹,z.2),inv_mul_cancel₀ hy,Or.inr rfl⟩

theorem hyperbola_arithmetic_bad {K : Type*} [Field K] (z : K × K) :
    (∀ n : ℕ, 0 < n → ¬ Function.Injective
      (scalarObservation (fun (_ : Fin 1) => z.1*z.2-1) n)) ↔ z.1*z.2=1 := by
  rw [persistent_scalar_iff]
  simp [sub_eq_zero]

theorem hyperbola_edit_not_closed :
    ¬ IsClosed {z : ℝ × ℝ | hyperbolaEdit z} := by
  let A : Set (ℝ × ℝ) := {z | hyperbolaEdit z}
  have hc : (0,0) ∈ closure A := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    refine ⟨(ε/2,0),?_,?_⟩
    · exact (hyperbola_edit_iff _).mpr (Or.inl (by linarith))
    · rw [Prod.dist_eq]
      simp [Real.dist_eq, abs_of_pos hε, abs_of_nonneg (by linarith : 0 ≤ ε/2)]
      <;> linarith
  intro h
  change IsClosed A at h
  rw [h.closure_eq] at hc
  exact (by simpa [A,hyperbola_edit_iff] using hc : False)

/-- Any continuous real or complex signal has a closed zero locus.
    Thus no continuous signal, in particular a pole-free rational one,
    has the exact hyperbola edit projection as its failure locus. -/
theorem hyperbola_no_continuous_zero_set {L : Type*} [TopologicalSpace L] [T1Space L] [Zero L]
    (f : ℝ × ℝ → L) (h : Continuous f) :
    ¬ ∀ z, f z = 0 ↔ hyperbolaEdit z := by
  intro he
  apply hyperbola_edit_not_closed
  have e : {z : ℝ × ℝ | hyperbolaEdit z} = f ⁻¹' {0} := by
    ext z
    exact (he z).symm
  rw [e]
  exact isClosed_singleton.preimage h

end Nightfall.Recoverability
