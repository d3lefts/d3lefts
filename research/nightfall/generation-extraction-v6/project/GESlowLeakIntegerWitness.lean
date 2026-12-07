import GESlowLeakLatentApprox

namespace Nightfall.GEv6
open Finset
noncomputable section

/-- Every integer depth below the real rate threshold is excluded by
the information-rate witness, including a nonintegral threshold. -/
theorem slow_leak_admits_integer_witness (rate : ℕ → ℝ) (Q : ℕ) (ρ γ : ℝ)
    (hρ : 0 < ρ) (hγ : 0 < γ) (hQ : 2*γ/ρ ≤ (Q:ℝ))
    (hcap : ∀ j < Q, rate j ≤ ρ) :
    ∀ m < ⌈2*γ/ρ⌉₊, (∑ j ∈ range m, rate j) < 2*γ := by
  intro m hm
  have hmc : (m:ℝ) < 2*γ/ρ := by
    by_contra! ho
    exact (not_le_of_gt hm) (Nat.ceil_le.mpr ho)
  have hmQ : m ≤ Q := by exact_mod_cast (hmc.le.trans hQ)
  calc
    _ ≤ ∑ _j ∈ range m, ρ := Finset.sum_le_sum fun j hj =>
      hcap j ((Finset.mem_range.mp hj).trans_le hmQ)
    _ = (m:ℝ)*ρ := by simp [nsmul_eq_mul]
    _ < 2*γ := (lt_div_iff₀ hρ).mp hmc

theorem slow_leak_rescaled_witness (τ η P v : ℝ)
    (hτ : 0 ≤ τ) (hη : 0 ≤ η) (hP : 1 ≤ P) :
    v-(Real.sqrt τ+Real.sqrt η)^2 ≤ v-(Real.sqrt (τ/P)+Real.sqrt η)^2 := by
  have hp0 : 0 < P := by linarith
  have hle : τ/P ≤ τ := (div_le_iff₀ hp0).mpr (by nlinarith [mul_nonneg hτ (sub_nonneg.mpr hP)])
  have hs : Real.sqrt (τ/P) + Real.sqrt η ≤ Real.sqrt τ + Real.sqrt η :=
    add_le_add (Real.sqrt_le_sqrt hle) le_rfl
  have hpow := pow_le_pow_left₀ (show 0 ≤ Real.sqrt (τ/P)+Real.sqrt η by positivity) hs 2
  linarith

/-- Joins the admitted Wyner certificate and the integer information-rate
witness without assuming monotonicity of the unrelated witness rules. -/
theorem slow_leak_certificate_comparison_admitted (rate : ℕ → ℝ) (Q info cert : ℕ)
    (A J P ρ γ : ℝ)
    (hA : 0 ≤ A) (hP : 1 ≤ P) (hρ : 0 < ρ) (hγ : 0 < γ)
    (hQ : 2*γ/ρ ≤ (Q:ℝ)) (hcap : ∀ j < Q, rate j ≤ ρ)
    (hcert : cert ≤ Q) (hceil : Q = ⌈A*(1+J)⌉₊)
    (hcost : 0 ≤ A*(1+J)) (hJ : J*ρ ≤ P*γ)
    (hadmit : ∀ k : ℕ, (∀ m < k, (∑ j ∈ range m, rate j) < 2*γ) → k ≤ info) :
    (cert:ℝ) ≤ (A+1)*(1+P)*(1+(info:ℝ)) := by
  have hc := hadmit _ (slow_leak_admits_integer_witness rate Q ρ γ hρ hγ hQ hcap)
  have hi : 2*γ/ρ ≤ (info:ℝ) := Nat.ceil_le.mp hc
  have hcert' : (cert:ℝ) ≤ A*(1+J)+1 := by
    have hcq : (cert:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hcert
    rw [hceil] at hcq
    exact hcq.trans (Nat.ceil_lt_add_one hcost).le
  exact slow_leak_certificate_comparison A P J γ ρ cert info hA (by linarith)
    (by positivity) hρ hJ hcert' (by linarith)

end
end Nightfall.GEv6
