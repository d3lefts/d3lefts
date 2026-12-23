import GSExactStatements

/-! # Coset concatenation: definitions and frozen propositions -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Defs
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The coset concatenation: block `i` of a word lies in `a i • g + R` for an outer word
`a ∈ A`. -/
def cosetConcat (A : Code α) (R : Code β) (g : Word β) : Code (α × β) where
  carrier := {w | ∃ a ∈ A, ∀ i, (fun j => w (i, j)) + a i • g ∈ R}
  zero_mem' := ⟨0, A.zero_mem, fun i => by
    have h : (fun j => (0 : Word (α × β)) (i, j)) + (0 : Word α) i • g = 0 := by
      funext j
      simp
    rw [h]
    exact R.zero_mem⟩
  add_mem' := by
    rintro w w' ⟨a, ha, h⟩ ⟨a', ha', h'⟩
    refine ⟨a + a', A.add_mem ha ha', fun i => ?_⟩
    have e : (fun j => (w + w') (i, j)) + (a + a') i • g =
        ((fun j => w (i, j)) + a i • g) + ((fun j => w' (i, j)) + a' i • g) := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact R.add_mem (h i) (h' i)
  smul_mem' := by
    rintro t w ⟨a, ha, h⟩
    refine ⟨t • a, A.smul_mem t ha, fun i => ?_⟩
    have e : (fun j => (t • w) (i, j)) + (t • a) i • g =
        t • ((fun j => w (i, j)) + a i • g) := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact R.smul_mem t (h i)

/-- `δ`: the least weight in the coset `g + R`. -/
noncomputable def cosetDist (R : Code β) (g : Word β) : ℕ :=
  sInf {w | ∃ r ∈ R, wt (g + r) = w}

end Defs

/-- Proposition 15.1 (1), with the two conventions for zero codes spelled out. -/
def claimConcatDistance : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Code α) (R : Code β) (g : Word β), g ∉ R → A ≠ ⊥ →
      (R ≠ ⊥ → minDist (cosetConcat A R g) =
        min (minDist R) (cosetDist R g * minDist A)) ∧
      (R = ⊥ → minDist (cosetConcat A R g) = cosetDist R g * minDist A)

/-- Proposition 15.1 (2). -/
def claimConcatSpan : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Code α) (R : Code β) (g : Word β), g ∉ R →
      (A ≠ ⊤ ∨ R = ⊥ → spanWeight (cosetConcat A R g) =
        max (spanWeight R) (cosetDist R g * spanWeight A)) ∧
      (A = ⊤ → Nonempty α → spanWeight (cosetConcat A R g) =
        spanWeight (R ⊔ Submodule.span (ZMod 2) {g}))

/-- Proposition 15.1 (3), with the description of the dual that it uses. -/
def claimConcatDual : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Code α) (R : Code β) (g g' : Word β), g' ∈ dualCode R → ∑ j, g j * g' j = 1 →
      dualCode (cosetConcat A R g) = cosetConcat (dualCode A)
        (dualCode (R ⊔ Submodule.span (ZMod 2) {g})) g' ∧
      cosetDist (dualCode (R ⊔ Submodule.span (ZMod 2) {g})) g' =
        sInf {w | ∃ y ∈ dualCode R, y ∉ dualCode (R ⊔ Submodule.span (ZMod 2) {g}) ∧
          wt y = w} ∧
      (A ≠ ⊥ → dualOrder (cosetConcat A R g) =
        max (spanWeight (dualCode (R ⊔ Submodule.span (ZMod 2) {g})))
          (cosetDist (dualCode (R ⊔ Submodule.span (ZMod 2) {g})) g' * dualOrder A))

/-! ### The seven-share block -/

/-- The `[7,3,4]` simplex code, by its parity checks. -/
def simplex : Code (Fin 7) where
  carrier := {x | x 2 = x 0 + x 1 ∧ x 4 = x 0 + x 3 ∧ x 5 = x 1 + x 3 ∧
    x 6 = x 0 + x 1 + x 3}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Pi.add_apply, h1, k1, Pi.add_apply, Pi.add_apply]; ring
    · rw [Pi.add_apply, h2, k2, Pi.add_apply, Pi.add_apply]; ring
    · rw [Pi.add_apply, h3, k3, Pi.add_apply, Pi.add_apply]; ring
    · rw [Pi.add_apply, h4, k4, Pi.add_apply, Pi.add_apply, Pi.add_apply]; ring
  smul_mem' := by
    rintro t x ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, h1]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, h2]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, h3]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, h4]; ring

/-- A code together with its finite set of sites. -/
structure Memory where
  sites : Type
  fin : Fintype sites
  dec : DecidableEq sites
  code : Code sites

attribute [instance] Memory.fin Memory.dec

/-- One more level of the seven-share encoding. -/
abbrev Memory.next (B : Memory) : Memory :=
  ⟨B.sites × Fin 7, inferInstance, inferInstance, cosetConcat B.code simplex 1⟩

/-- Corollary 15.2. -/
def claimSeparation : Prop :=
  ∀ (α : Type) [i : Fintype α] [d : DecidableEq α] (A : Code α),
    2 ≤ minDist A → 2 ≤ spanWeight A → 2 ≤ dualOrder A → ∀ L, 1 ≤ L →
      let B : Memory := Memory.next^[L] ⟨α, i, d, A⟩
      minDist B.code = 4 ∧
      (∀ (r : ℕ) (b : Module.Basis (Fin r) (ZMod 2) B.code),
        IsCertThreshold (fun j => (b j : Word B.sites)) 4) ∧
      spanWeight B.code = 3 ^ L * spanWeight A ∧
      dualOrder B.code = 3 ^ L * dualOrder A ∧
      ∀ ζ : Word B.sites → ℂ, (∀ c ∈ B.code, ‖ζ c‖ = 1) →
        3 ^ L * spanWeight A ≤ detOrder (phaseMemory B.code ζ)

end Nightfall.GeometryOfStatistics
