import Mathlib

/-! # Section 4: observation interfaces and predictive kernels (definitions and statements) -/

namespace Nightfall.Realization

/-- `T_w` for a word `w`, first letter first, (2.4). -/
def wordMap {E V : Type} [AddCommGroup V] [Module ℝ V] (T : E → V →ₗ[ℝ] V) : List E → V →ₗ[ℝ] V
  | [] => LinearMap.id
  | e :: w => (wordMap T w).comp (T e)

/-- Axiom O-1: the predictive kernel `N_O = ⋂_w ker (O T_w)`. -/
def predKer {E V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (T : E → V →ₗ[ℝ] V) (O : V →ₗ[ℝ] W) : Submodule ℝ V :=
  ⨅ w : List E, LinearMap.ker (O.comp (wordMap T w))

/-- **Theorem 4.1.** -/
def claim_4_1 : Prop :=
  ∀ (E V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (T : E → V →ₗ[ℝ] V) (O : V →ₗ[ℝ] W),
    IsGreatest {S : Submodule ℝ V | (∀ e, S.map (T e) ≤ S) ∧ S ≤ LinearMap.ker O}
      (predKer T O) ∧
    ∃ (T' : E → (V ⧸ predKer T O) →ₗ[ℝ] (V ⧸ predKer T O)) (O' : (V ⧸ predKer T O) →ₗ[ℝ] W),
      (∀ e x, T' e ((predKer T O).mkQ x) = (predKer T O).mkQ (T e x)) ∧
      (∀ x, O' ((predKer T O).mkQ x) = O x) ∧
      (∀ w x, O (wordMap T w x) = O' (wordMap T' w ((predKer T O).mkQ x))) ∧
      (∀ u₀ : V →ₗ[ℝ] ℝ,
        ((∀ w x y, x - y ∈ predKer T O → u₀ (wordMap T w x) = u₀ (wordMap T w y)) ↔
          predKer T O ≤ LinearMap.ker u₀) ∧
        (predKer T O ≤ LinearMap.ker u₀ → ∃ u' : (V ⧸ predKer T O) →ₗ[ℝ] ℝ,
          ∀ w x, u₀ (wordMap T w x) = u' (wordMap T' w ((predKer T O).mkQ x))) ∧
        ∀ ℓ : W →ₗ[ℝ] ℝ, u₀ = ℓ.comp O → predKer T O ≤ LinearMap.ker u₀)

/-- **Proposition 4.2.** -/
def claim_4_2 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (C : PointedCone ℝ V) (u₀ : V →ₗ[ℝ] ℝ) (N : Submodule ℝ V),
    IsClosed (C : Set V) → (∀ x ∈ C, -x ∈ C → x = 0) →
    IsCompact {x | x ∈ C ∧ u₀ x = 1} →
    (∀ x ∈ C, ∃ a : ℝ, 0 ≤ a ∧ ∃ b ∈ C, u₀ b = 1 ∧ x = a • b) →
    N ≤ LinearMap.ker u₀ → (∀ x ∈ C, x ∈ N → x = 0) →
    ∃ u' : (V ⧸ N) →ₗ[ℝ] ℝ, (∀ x, u' (N.mkQ x) = u₀ x) ∧
      IsClosed (N.mkQ '' (C : Set V)) ∧
      (∀ x y, x ∈ N.mkQ '' (C : Set V) → y ∈ N.mkQ '' (C : Set V) →
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a • x + b • y ∈ N.mkQ '' (C : Set V)) ∧
      (∀ y ∈ N.mkQ '' (C : Set V), -y ∈ N.mkQ '' (C : Set V) → y = 0) ∧
      {y | y ∈ N.mkQ '' (C : Set V) ∧ u' y = 1} = N.mkQ '' {x | x ∈ C ∧ u₀ x = 1} ∧
      IsCompact {y | y ∈ N.mkQ '' (C : Set V) ∧ u' y = 1} ∧
      (∀ y ∈ N.mkQ '' (C : Set V), ∃ a : ℝ, 0 ≤ a ∧
        ∃ b ∈ N.mkQ '' (C : Set V), u' b = 1 ∧ y = a • b) ∧
      ((∀ v, ∃ x ∈ C, ∃ y ∈ C, v = x - y) →
        ∀ v, ∃ x ∈ N.mkQ '' (C : Set V), ∃ y ∈ N.mkQ '' (C : Set V), v = x - y)

/-- **Theorem 4.3.** -/
def claim_4_3 : Prop :=
  ∀ (V W₀ W₁ : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W₀] [Module ℝ W₀] [AddCommGroup W₁] [Module ℝ W₁]
    (O₀ : V →ₗ[ℝ] W₀) (O₁ : V →ₗ[ℝ] W₁),
    let K₀ := LinearMap.ker O₀
    let K₁ := LinearMap.ker O₁
    (∃ (α : (V ⧸ (K₀ ⊓ K₁)) →ₗ[ℝ] (V ⧸ K₀) × (V ⧸ K₁))
        (β : (V ⧸ K₀) × (V ⧸ K₁) →ₗ[ℝ] (V ⧸ (K₀ ⊔ K₁))),
      (∀ x, α ((K₀ ⊓ K₁).mkQ x) = (K₀.mkQ x, K₁.mkQ (-x))) ∧
      (∀ u v, β (K₀.mkQ u, K₁.mkQ v) = (K₀ ⊔ K₁).mkQ (u + v)) ∧
      Function.Injective α ∧ Function.Exact α β ∧ Function.Surjective β) ∧
    let G : ℤ := Module.finrank ℝ (K₀ ⧸ (K₀ ⊓ K₁).submoduleOf K₀)
    let L : ℤ := Module.finrank ℝ (K₁ ⧸ (K₀ ⊓ K₁).submoduleOf K₁)
    let r₀₁ : ℤ := Module.finrank ℝ (LinearMap.range (O₀.prod O₁))
    let r₀ : ℤ := Module.finrank ℝ (LinearMap.range O₀)
    let r₁ : ℤ := Module.finrank ℝ (LinearMap.range O₁)
    G = r₀₁ - r₀ ∧ L = r₀₁ - r₁ ∧ G - L = r₁ - r₀ ∧
      G - L = (Module.finrank ℝ K₀ : ℤ) - Module.finrank ℝ K₁

end Nightfall.Realization
