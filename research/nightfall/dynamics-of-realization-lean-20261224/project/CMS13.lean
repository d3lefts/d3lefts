import Mathlib

/-! # Monograph Sections 12.2 and 13: entropy of histories, realization fibres, ordered selection
(statements) -/

namespace Nightfall.Monograph

/-- Shannon entropy of a finite family of weights. -/
noncomputable def shannon {A : Type} [Fintype A] (p : A → ℝ) : ℝ := ∑ a, Real.negMulLog (p a)

/-- **Section 12.2.** Chain rule for a history extended by one event, with nonnegative increment;
a selected history, as a point mass, has zero entropy. -/
def claim_12_2 : Prop :=
  (∀ (A B : Type) [Fintype A] [Fintype B] (p : A × B → ℝ), (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
    let q : A → ℝ := fun a => ∑ b, p (a, b)
    shannon p - shannon q = ∑ a, q a * shannon (fun b => p (a, b) / q a) ∧
      0 ≤ shannon p - shannon q) ∧
  ∀ (A : Type) [Fintype A] [DecidableEq A] (a₀ : A), shannon (fun a => if a = a₀ then 1 else 0) = 0

/-- The defect of transported representatives. -/
def defect {E B E' B' : Type} [AddCommGroup E'] (s : B → E) (s' : B' → E') (TE : E → E')
    (TB : B → B') (b : B) : E' := TE (s b) - s' (TB b)

/-- **Theorem 13.1.** Exactness is stated element by element at each place of the sequence. -/
def claim_13_1 : Prop :=
  ∀ (R E B E' B' E'' B'' Y : Type) [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup B]
    [Module R B] [AddCommGroup E'] [Module R E'] [AddCommGroup B'] [Module R B'] [AddCommGroup E'']
    [Module R E''] [AddCommGroup B''] [Module R B''] [AddCommGroup Y] [Module R Y]
    (D : E →ₗ[R] B) (D' : E' →ₗ[R] B') (D'' : E'' →ₗ[R] B'') (s : B → E) (s' : B' → E')
    (s'' : B'' → E'') (TE : E →ₗ[R] E') (TB : B →ₗ[R] B') (UE : E' →ₗ[R] E'') (UB : B' →ₗ[R] B''),
    (∀ b, D (s b) = b) → (∀ b, D' (s' b) = b) → (∀ b, D'' (s'' b) = b) → s' 0 = 0 →
    (∀ e, D' (TE e) = TB (D e)) → (∀ e, D'' (UE e) = UB (D' e)) →
    -- the fibre and its transport
    (∀ e b, D e = b ↔ ∃ r ∈ LinearMap.ker D, e = s b + r) ∧
    (∀ b, defect s s' TE TB b ∈ LinearMap.ker D') ∧
    (∀ b, ∀ r ∈ LinearMap.ker D, TE r ∈ LinearMap.ker D' ∧
      TE (s b + r) = s' (TB b) + (TE r + defect s s' TE TB b)) ∧
    (∀ b, defect s s'' (UE ∘ TE) (UB ∘ TB) b =
      UE (defect s s' TE TB b) + defect s' s'' UE UB (TB b)) ∧
    -- ambiguity of a linear target
    (∀ (L : E →ₗ[R] Y) (b : B), L '' {e | D e = b} =
        {y | ∃ z ∈ (LinearMap.ker D).map L, y = L (s b) + z}) ∧
    (∀ L : E →ₗ[R] Y, Nonempty ((↥(LinearMap.ker D) ⧸
        (LinearMap.ker L).submoduleOf (LinearMap.ker D)) ≃ₗ[R] (LinearMap.ker D).map L)) ∧
    -- the connecting map and the exact sequence
    ∃ del : LinearMap.ker TB →ₗ[R]
        ↥(LinearMap.ker D') ⧸ ((LinearMap.ker D).map TE).submoduleOf (LinearMap.ker D'),
      (∀ (b : LinearMap.ker TB) (h : defect s s' TE TB b ∈ LinearMap.ker D'),
        del b = Submodule.Quotient.mk ⟨_, h⟩) ∧
      (∀ e, TE e = 0 → (D e = 0 ↔ e ∈ LinearMap.ker D ⊓ LinearMap.ker TE)) ∧
      (∀ b : LinearMap.ker TB, del b = 0 ↔ ∃ e, TE e = 0 ∧ D e = b) ∧
      (∀ k : LinearMap.ker D', Submodule.Quotient.mk k ∈ LinearMap.range del ↔
        (k : E') ∈ LinearMap.range TE) ∧
      (∀ e', D' e' ∈ LinearMap.range TB ↔ ∃ k ∈ LinearMap.ker D', e' - k ∈ LinearMap.range TE) ∧
      ∀ b', ∃ e', D' e' = b'

/-- An involutive automorphism of a lattice-ordered group. -/
structure Reversal (E : Type) [AddCommGroup E] [Lattice E] where
  toFun : E →+ E
  invol : ∀ a, toFun (toFun a) = a
  sup : ∀ a b, toFun (a ⊔ b) = toFun a ⊔ toFun b

/-- **Theorem 13.2.** Only the lattice-ordered group structure of the vector lattice is used. -/
def claim_13_2 : Prop :=
  ∀ (E F G : Type) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [AddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] (τ : Reversal E)
    (τ' : Reversal F) (j : E), τ.toFun j = -j →
    (∀ f, (f - τ.toFun f = j ∧ 0 ≤ f) ↔ ∃ r, r - τ.toFun r = 0 ∧ 0 ≤ r ∧ f = j ⊔ 0 + r) ∧
    (∀ f, 0 ≤ f → f - τ.toFun f = j →
      (Set.InjOn (fun g => g - τ.toFun g) (Set.Icc 0 f) ↔ f = j ⊔ 0)) ∧
    ∀ T : E →+ F, (∀ x, 0 ≤ x → 0 ≤ T x) → (∀ x, T (τ.toFun x) = τ'.toFun (T x)) →
      T (j ⊔ 0) - T j ⊔ 0 = T (j ⊔ 0) ⊓ T (-j ⊔ 0) ∧ 0 ≤ T (j ⊔ 0) - T j ⊔ 0 ∧
      τ'.toFun (T (j ⊔ 0) - T j ⊔ 0) = T (j ⊔ 0) - T j ⊔ 0 ∧
      ∀ U : F →+ G, U (T (j ⊔ 0)) - U (T j) ⊔ 0 =
        U (T (j ⊔ 0) - T j ⊔ 0) + (U (T j ⊔ 0) - U (T j) ⊔ 0)

end Nightfall.Monograph
