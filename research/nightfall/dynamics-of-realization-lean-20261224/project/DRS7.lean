import DRS4

/-! # Section 7: predictive weights and finite equivalence (definitions and statements) -/

open MeasureTheory

namespace Nightfall.Realization

/-- Axiom PW-1: consistent weights on all finite words of action–outcome letters. -/
structure Weights (A E : Type) [Fintype E] where
  w : List (A × E) → ℝ
  nonneg : ∀ h, 0 ≤ w h
  nil : w [] = 1
  sum : ∀ h a, ∑ e, w (h ++ [(a, e)]) = w h

variable {A E : Type} [Fintype E]

/-- The unnormalized continuation row `r_h`, (7.1). -/
def Weights.row (M : Weights A E) (h : List (A × E)) : List (A × E) → ℝ := fun v => M.w (h ++ v)

/-- The normalized continuation row `k_h`, (7.1). -/
noncomputable def Weights.nrow (M : Weights A E) (h : List (A × E)) : List (A × E) → ℝ :=
  fun v => M.w (h ++ v) / M.w h

/-- `V_w`. -/
def Weights.V (M : Weights A E) : Submodule ℝ (List (A × E) → ℝ) :=
  Submodule.span ℝ (Set.range M.row)

/-- `C_w`: finite nonnegative combinations of rows. -/
def Weights.C (M : Weights A E) : PointedCone ℝ (List (A × E) → ℝ) :=
  Submodule.span {c : ℝ // 0 ≤ c} (Set.range M.row)

/-- The normalized base of a set of row vectors, for `u₀(x) = x(∅)`. -/
def baseOf (C : Set (List (A × E) → ℝ)) : Set (List (A × E) → ℝ) := {x | x ∈ C ∧ x [] = 1}

/-- The shift `T_{(a,e)}`, (7.2). -/
def shift (s : A × E) : (List (A × E) → ℝ) →ₗ[ℝ] (List (A × E) → ℝ) where
  toFun x := fun v => x (s :: v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A set is a pointed cone: closed under nonnegative combinations, with no line. -/
def IsPointedCone {F : Type} [AddCommGroup F] [Module ℝ F] (C : Set F) : Prop :=
  0 ∈ C ∧ (∀ x ∈ C, ∀ y ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a • x + b • y ∈ C) ∧
    ∀ x ∈ C, -x ∈ C → x = 0

/-- `C - C = V`. -/
def Generates {F : Type} [AddCommGroup F] [Module ℝ F] (C : Set F) (V : Submodule ℝ F) : Prop :=
  ∀ x, x ∈ V ↔ ∃ y ∈ C, ∃ z ∈ C, x = y - z

/-- **Lemma 7.1.** -/
def claim_7_1 : Prop :=
  ∀ (A E : Type) [Fintype E] (M : Weights A E),
    (∀ h v, 0 ≤ M.w (h ++ v) ∧ M.w (h ++ v) ≤ M.w h) ∧
    M.V = Submodule.span ℝ {k | ∃ h, 0 < M.w h ∧ k = M.nrow h} ∧
    M.C = Submodule.span {c : ℝ // 0 ≤ c} {k | ∃ h, 0 < M.w h ∧ k = M.nrow h} ∧
    baseOf (M.C : Set (List (A × E) → ℝ)) = convexHull ℝ {k | ∃ h, 0 < M.w h ∧ k = M.nrow h} ∧
    IsPointedCone (M.C : Set (List (A × E) → ℝ)) ∧
    Generates (M.C : Set (List (A × E) → ℝ)) M.V ∧
    ∀ x ∈ M.C, ∀ v, 0 ≤ x v ∧ x v ≤ x []

/-- **Theorem 7.2.** Closures are taken for pointwise convergence; on the finite-dimensional space
`V_w` this is the usual topology. -/
def claim_7_2 : Prop :=
  ∀ (A E : Type) [Fintype E] (M : Weights A E) [FiniteDimensional ℝ M.V],
    let Ĉ : Set (List (A × E) → ℝ) := closure (M.C : Set (List (A × E) → ℝ))
    -- 1
    (IsPointedCone (M.C : Set (List (A × E) → ℝ)) ∧
      Generates (M.C : Set (List (A × E) → ℝ)) M.V ∧
      baseOf (M.C : Set (List (A × E) → ℝ)) ⊆ baseOf Ĉ ∧
      Ĉ ⊆ M.V ∧ IsClosed Ĉ ∧ IsPointedCone Ĉ ∧ Generates Ĉ M.V ∧ IsCompact (baseOf Ĉ)) ∧
    -- 2
    (IsClosed (M.C : Set (List (A × E) → ℝ)) →
      baseOf (M.C : Set (List (A × E) → ℝ)) = baseOf Ĉ ∧
      IsCompact (baseOf (M.C : Set (List (A × E) → ℝ)))) ∧
    ((Set.range M.row).Finite → IsClosed (M.C : Set (List (A × E) → ℝ))) ∧
    -- 3
    (∀ s, (∀ x ∈ M.C, shift s x ∈ M.C) ∧ (∀ x ∈ Ĉ, shift s x ∈ Ĉ) ∧
      (∀ h, shift s (M.row h) = M.row (h ++ [s])) ∧
      ∀ h, 0 < M.w h → 0 < M.w (h ++ [s]) →
        shift s (M.nrow h) = (M.w (h ++ [s]) / M.w h) • M.nrow (h ++ [s])) ∧
    (∀ h s, 0 < M.w h → M.w (h ++ [s]) = 0 → shift s (M.nrow h) = 0) ∧
    (∀ a, ∀ x ∈ Ĉ, ∑ e, shift (a, e) x [] = x []) ∧
    -- 4
    ∀ (W : Type) [AddCommGroup W] [Module ℝ W] (S : A × E → W →ₗ[ℝ] W) (v₀ : W) (u : W →ₗ[ℝ] ℝ),
      (∀ h, u (wordMap S h v₀) = M.w h) →
      let R := Submodule.span ℝ (Set.range fun h => wordMap S h v₀)
      Module.rank ℝ M.V ≤ Module.rank ℝ R ∧
      (Module.rank ℝ R = Module.rank ℝ M.V →
        ∃ Φ : R ≃ₗ[ℝ] M.V,
          (∀ h, ∀ x : R, (x : W) = wordMap S h v₀ → (Φ x : List (A × E) → ℝ) = M.row h) ∧
          (∀ s, ∀ x y : R, (y : W) = S s x →
            (Φ y : List (A × E) → ℝ) = shift s (Φ x : List (A × E) → ℝ)) ∧
          ∀ x : R, (Φ x : List (A × E) → ℝ) [] = u x)

/-- **Proposition 7.3.** -/
def claim_7_3 : Prop :=
  ∃ M : Weights Unit Bool,
    FiniteDimensional ℝ M.V ∧ Module.finrank ℝ M.V = 2 ∧
    IsPointedCone (M.C : Set (List (Unit × Bool) → ℝ)) ∧
    Generates (M.C : Set (List (Unit × Bool) → ℝ)) M.V ∧
    (∀ x ∈ baseOf (M.C : Set (List (Unit × Bool) → ℝ)), ∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧
    ¬ IsClosed (M.C : Set (List (Unit × Bool) → ℝ)) ∧
    ¬ IsCompact (baseOf (M.C : Set (List (Unit × Bool) → ℝ))) ∧
    ∃ f₀ f₁ : List (Unit × Bool) → ℝ, f₀ ≠ f₁ ∧
      baseOf (M.C : Set (List (Unit × Bool) → ℝ)) = openSegment ℝ f₀ f₁ ∧
      f₀ ∉ M.C ∧ f₁ ∉ M.C

/-- The letter word of an outcome sequence under a deterministic adaptive policy, started after the
outcomes `past`. -/
def policyWord (π : List E → A) : List E → List E → List (A × E)
  | _, [] => []
  | past, e :: o => (π past, e) :: policyWord π (past ++ [e]) o

/-- **Lemma 7.4.** -/
def claim_7_4 : Prop :=
  ∀ (A E : Type) [Fintype E] (M : Weights A E) (n : ℕ),
    (∀ π : List E → A, ∑ o : Fin n → E, M.w (policyWord π [] (List.ofFn o)) = 1) ∧
    ∀ (ι : Type) [Fintype ι] (c : ι → ℝ) (π : ι → List E → A), (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
      ∑ o : Fin n → E, ∑ i, c i * M.w (policyWord (π i) [] (List.ofFn o)) = 1

/-- Equality of all finite adaptive transcript laws, for deterministic policies and for policies
chosen by an independent random seed. -/
def OpEquiv (M₁ M₂ : Weights A E) : Prop :=
  (∀ (π : List E → A) (o : List E), M₁.w (policyWord π [] o) = M₂.w (policyWord π [] o)) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → List E → A)
    (o : List E), ∫ ω, M₁.w (policyWord (π ω) [] o) ∂μ = ∫ ω, M₂.w (policyWord (π ω) [] o) ∂μ

/-- **Theorem 7.5.** -/
def claim_7_5 : Prop :=
  ∀ (A E : Type) [Nonempty A] [Fintype E] (M₁ M₂ : Weights A E) [FiniteDimensional ℝ M₁.V]
    [FiniteDimensional ℝ M₂.V],
    (∀ h : List (A × E),
      h.length ≤ Module.finrank ℝ M₁.V + Module.finrank ℝ M₂.V - 1 → M₁.w h = M₂.w h) ↔
    OpEquiv M₁ M₂

/-- A linear model with letters `L`, admitted or not. -/
structure LinModel (L : Type) where
  V : Type
  [grp : AddCommGroup V]
  [mod : Module ℝ V]
  T : L → V →ₗ[ℝ] V
  v₀ : V
  u : V →ₗ[ℝ] ℝ

attribute [instance] LinModel.grp LinModel.mod

/-- Microscopic equivalence: a linear isomorphism carrying initial vector, normalization and every
symbol map, admitted or not. -/
def MicroEquiv {L : Type} (M₁ M₂ : LinModel L) : Prop :=
  ∃ Φ : M₁.V ≃ₗ[ℝ] M₂.V, Φ M₁.v₀ = M₂.v₀ ∧ (∀ x, M₂.u (Φ x) = M₁.u x) ∧
    ∀ l x, Φ (M₁.T l x) = M₂.T l (Φ x)

/-- **Corollary 7.6.** -/
def claim_7_6 : Prop :=
  (∀ (A E : Type) [Nonempty A] [Fintype E] (M₁ M₂ : Weights A E) [FiniteDimensional ℝ M₁.V]
    [FiniteDimensional ℝ M₂.V],
    OpEquiv M₁ M₂ ↔ ∀ h : List (A × E),
      h.length ≤ Module.finrank ℝ M₁.V + Module.finrank ℝ M₂.V - 1 → M₁.w h = M₂.w h) ∧
  ∃ (L₁ L₂ : LinModel ((Unit × Bool) ⊕ Unit)) (M₁ M₂ : Weights Unit Bool),
    (∀ h, M₁.w h = L₁.u (wordMap (fun s => L₁.T (Sum.inl s)) h L₁.v₀)) ∧
    (∀ h, M₂.w h = L₂.u (wordMap (fun s => L₂.T (Sum.inl s)) h L₂.v₀)) ∧
    FiniteDimensional ℝ M₁.V ∧ FiniteDimensional ℝ M₂.V ∧ OpEquiv M₁ M₂ ∧ ¬ MicroEquiv L₁ L₂

end Nightfall.Realization
