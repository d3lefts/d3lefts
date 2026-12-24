import DRS9

/-! # Monograph Section 5: statistical accessibility (statements) -/

open scoped Matrix ComplexOrder

namespace Nightfall.Monograph

open Nightfall.Realization

/-- **Section 5.1.** Determination, the loss filtration, the ledger (4) and its exact sequence. -/
def claim_5_ledger : Prop :=
  ∀ (K X Y Z : Type) [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] (M : X →ₗ[K] Y) (N : X →ₗ[K] Z),
    ((∀ x x', M x = M x' → N x = N x') ↔ LinearMap.ker M ≤ LinearMap.ker N) ∧
    (∀ B : Y →ₗ[K] Z, LinearMap.ker M ≤ LinearMap.ker (B.comp M) ∧
      (LinearMap.ker (B.comp M)).map M = LinearMap.range M ⊓ LinearMap.ker B) ∧
    (let L := LinearMap.ker M
     let L' := LinearMap.ker N
     ∃ (i : (X ⧸ (L ⊓ L')) →ₗ[K] (X ⧸ L) × (X ⧸ L')) (s : (X ⧸ L) × (X ⧸ L') →ₗ[K] (X ⧸ (L ⊔ L'))),
      (∀ x, i (Submodule.Quotient.mk x) = (Submodule.Quotient.mk x, Submodule.Quotient.mk (-x))) ∧
      (∀ x y, s (Submodule.Quotient.mk x, Submodule.Quotient.mk y) = Submodule.Quotient.mk (x + y)) ∧
      Function.Injective i ∧ Function.Exact i s ∧ Function.Surjective s) ∧
    (FiniteDimensional K X →
      let J := LinearMap.ker M ⊓ LinearMap.ker N
      let g : ℤ := Module.finrank K (LinearMap.range (M.prod N)) - Module.finrank K (LinearMap.range M)
      let l : ℤ := Module.finrank K (LinearMap.range (M.prod N)) - Module.finrank K (LinearMap.range N)
      g = Module.finrank K (↥(LinearMap.ker M) ⧸ J.submoduleOf (LinearMap.ker M)) ∧
      l = Module.finrank K (↥(LinearMap.ker N) ⧸ J.submoduleOf (LinearMap.ker N)) ∧
      (Module.finrank K (LinearMap.range N) : ℤ) - Module.finrank K (LinearMap.range M) = g - l)

/-- **Theorems 5.1 and 5.2**, with the ranks on Hermitian operators. -/
def claim_5_1_2 : Prop := claim_9_4

/-- The interface that records the coset labels of `U₁, …, U_t` in turn. -/
noncomputable def hist {n t : ℕ} (C : Submodule (ZMod 2) (Wd n))
    (U : Fin t → Submodule (ZMod 2) (Wd n)) (γ : ∀ j, Cosets C (U j)) :
    Module.End ℂ (Matrix C C ℂ) := (List.ofFn fun j => pinch C (U j) (γ j)).prod

/-- **Corollary 5.3.** A compatible history is one coset label for the intersection, an
incompatible one never occurs, and the interfaces have the same ranks. -/
def claim_5_3 : Prop :=
  ∀ (n t : ℕ) (C : Submodule (ZMod 2) (Wd n)) (U : Fin t → Submodule (ZMod 2) (Wd n)) (k : ℕ),
    let V := ⨅ j, U j
    (∀ x y : C, (∀ j, (Submodule.Quotient.mk x : Cosets C (U j)) = Submodule.Quotient.mk y) ↔
      (Submodule.Quotient.mk x : Cosets C V) = Submodule.Quotient.mk y) ∧
    (∀ x : C, hist C U (fun j => Submodule.Quotient.mk x) =
      pinch C V (Submodule.Quotient.mk x)) ∧
    (∀ γ, (¬ ∃ x : C, ∀ j, Submodule.Quotient.mk x = γ j) → hist C U γ = 0) ∧
    (let MH := LinearMap.pi fun γ => (Mk C k).comp (hist C U γ)
     cRank MH = cRank (MkU C V k) ∧
     cRank ((Mk C k).prod MH) = cRank ((Mk C k).prod (MkU C V k)))

/-- The code `{00, 11}`. -/
def repC : Submodule (ZMod 2) (Wd 2) where
  carrier := {x | x 0 = x 1}
  add_mem' h1 h2 := by simp_all
  zero_mem' := rfl
  smul_mem' c x h := by simp_all

/-- **Section 5.3, examples.** -/
def claim_5_examples : Prop :=
  repC = Submodule.span (ZMod 2) {![1, 1]} ∧
  (cRank (Mk repC 0) = 1 ∧ cRank (MkU repC ⊥ 0) = 2) ∧
  (cRank (Mk repC 1) = 2 ∧ cRank (MkU repC ⊥ 1) = 2) ∧
  (cRank (Mk repC 2) = 4 ∧ cRank (MkU repC ⊥ 2) = 2) ∧ claim_9_5 ∧ claim_9_6

/-- Hermitian operators, as a real vector space. -/
abbrev Herm (D : Type) : Type := ↥(selfAdjoint.submodule ℝ (Matrix D D ℂ))

/-- A linear interface restricted to Hermitian operators. -/
noncomputable def hermPart {D F : Type} [AddCommGroup F] [Module ℂ F] [Module ℝ F]
    [IsScalarTower ℝ ℂ F] (M : Matrix D D ℂ →ₗ[ℂ] F) : Herm D →ₗ[ℝ] F :=
  (M.restrictScalars ℝ).comp (Submodule.subtype _)

/-- `𝒥_H(X)_{xy} = (2/ħ) Im(H_{xy} X_{yx})`. -/
noncomputable def currOf {D : Type} (ħ : ℝ) (H : Matrix D D ℂ) : Herm D →ₗ[ℝ] (D → D → ℝ) where
  toFun X x y := 2 / ħ * (H x y * X.1 y x).im
  map_add' X Y := by
    funext x y
    show 2 / ħ * (H x y * (X.1 y x + Y.1 y x)).im =
      2 / ħ * (H x y * X.1 y x).im + 2 / ħ * (H x y * Y.1 y x).im
    rw [mul_add, Complex.add_im, mul_add]
  map_smul' r X := by
    funext x y
    show 2 / ħ * (H x y * (r • X.1 y x)).im = r * (2 / ħ * (H x y * X.1 y x).im)
    rw [mul_smul_comm, Complex.smul_im, smul_eq_mul]; ring

open Classical in
/-- **Theorem 5.4.** The dimension at full order is stated through ordered pairs, which count each
crossing edge twice. -/
def claim_5_4 : Prop :=
  ∀ (n : ℕ) (C U : Submodule (ZMod 2) (Wd n)) (k : ℕ) (ħ : ℝ) (H : Matrix C C ℂ), 0 < ħ →
    H.IsHermitian →
    let M := hermPart (MkU C U k)
    let J := currOf ħ H
    let A := (LinearMap.ker M).map J
    (Module.finrank ℝ A : ℤ) = Module.finrank ℝ (LinearMap.range (M.prod J)) -
      Module.finrank ℝ (LinearMap.range M) ∧
    ((∀ X Y, M X = M Y → J X = J Y) ↔ A = ⊥) ∧
    (∀ ρ : Herm C, ρ.1.PosDef → ρ.1.trace = 1 →
      ((∀ σ : Herm C, σ.1.PosSemidef → σ.1.trace = 1 → M σ = M ρ → J σ = J ρ) ↔ A = ⊥)) ∧
    ((∃ x y : C, H x y ≠ 0 ∧ x.1 + y.1 ∉ U) → A ≠ ⊥) ∧
    (n ≤ k → (A = ⊥ ↔ ∀ x y : C, x ≠ y → H x y ≠ 0 → x.1 + y.1 ∈ U) ∧
      2 * Module.finrank ℝ A = {p : C × C | H p.1 p.2 ≠ 0 ∧ p.1.1 + p.2.1 ∉ U}.ncard)

end Nightfall.Monograph
