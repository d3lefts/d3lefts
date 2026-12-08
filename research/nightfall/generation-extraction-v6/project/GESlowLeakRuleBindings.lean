import GESlowLeakCatalogueComparison

namespace Nightfall.GEv6
open Finset Nightfall.Route1Polylog
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-- At a fixed law and target class, rule L1 has the literal charge of
MEASURE v0.2. Its charge is structural, not defined by observation cost. -/
def wynerLeafCharge [Nonempty A] (p : (I → A) → ℝ) (d : ℕ) (τ : ℝ) : ℕ :=
  ⌈slowLeakBudgetPolynomial d (1/τ)*(1+wynerGen p)⌉₊

/-- Separate the actual L1 derivation from externally imported certificate
derivations. A proof of soundness is not part of membership in either set. -/
inductive WithWynerLeaf [Nonempty A] (p : (I → A) → ℝ) (d : ℕ) (τ : ℝ)
    (other : Set ℕ) : ℕ → Prop
  | wyner : WithWynerLeaf p d τ other (wynerLeafCharge p d τ)
  | imported {n : ℕ} : n ∈ other → WithWynerLeaf p d τ other n

/-- The least charge exists without attainment of the Wyner infimum. The
only externally supplied implication is for rules other than L1. -/
theorem wyner_catalogue_has_sound_least [Nonempty A]
    (p : (I → A) → ℝ) (d : ℕ) (τ : ℝ) (other : Set ℕ)
    (hp0 : ∀ x,0 ≤ p x) (hp1 : ∑ x,p x=1)
    (hd : 1 ≤ d) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hOther : ∀ n ∈ other, ObservationCostAt p d τ n) :
    ∃ cert : ℕ, IsLeast {n | WithWynerLeaf p d τ other n} cert ∧
      ObservationCostAt p d τ cert ∧ cert ≤ wynerLeafCharge p d τ := by
  classical
  have hs {n : ℕ} (hn : WithWynerLeaf p d τ other n) : ObservationCostAt p d τ n := by
    cases hn with
    | wyner => exact slow_leak_polynomial_wyner_leaf p hp0 hp1 d hd τ hτ hτ1
    | imported himp => exact hOther _ himp
  let h : ∃ n, WithWynerLeaf p d τ other n := ⟨_, .wyner⟩
  let c := Nat.find h
  have hc : WithWynerLeaf p d τ other c := Nat.find_spec h
  have hmin (n : ℕ) (hn : WithWynerLeaf p d τ other n) : c ≤ n := Nat.find_min' h hn
  exact ⟨c,⟨hc,fun _ hn => hmin _ hn⟩,hs hc,hmin _ .wyner⟩

variable {T : Type} [Fintype T]

/-- An actual admissible prefix of the MEASURE v0.2 Lemma I witness.
The profile at step j+1 maximizes over legal, positive-mass cylinders. -/
def actualInformationWitness (w : T → ℝ) (Q : T → (I → A) → ℝ)
    (margin : ℝ) (k : ℕ) : Prop :=
  ∀ m < k, (∑ j ∈ range m, fixedAssignmentLeakMax (j+1) w Q) < 2*margin

/-- Insert the literal information-rate witness among any additional rule
charges. No monotonicity of those other rules is used after rescaling. -/
theorem actual_information_witness_dominates_threshold
    (w : T → ℝ) (Q : T → (I → A) → ℝ) (Q0 info : ℕ)
    (other : Set ℕ) (γ γ' : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ γ')
    (hρ : 0 < fixedAssignmentLeakMax Q0 w Q)
    (hQ0 : 2*γ/fixedAssignmentLeakMax Q0 w Q ≤ (Q0:ℝ))
    (hinfo : IsGreatest ({k | actualInformationWitness w Q γ' k} ∪ other) info) :
    ⌈2*γ/fixedAssignmentLeakMax Q0 w Q⌉₊ ≤ info :=
  hinfo.2 (Or.inl (slow_leak_actual_integer_witness w Q Q0 γ γ' hγ hγ' hρ hQ0))

end
end Nightfall.GEv6
