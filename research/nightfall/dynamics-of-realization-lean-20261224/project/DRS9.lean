import Mathlib

/-! # Section 9: structural and statistical transport (definitions and statements) -/

open scoped TensorProduct Matrix

namespace Nightfall.Realization

section Obstruction
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- The signed obstruction `(P ∩ Q)/R`, for `R` any subspace. -/
abbrev Ob (P Q R : Submodule K V) : Type := ↥(P ⊓ Q) ⧸ R.submoduleOf (P ⊓ Q)

end Obstruction

/-- **Theorem 9.1.** -/
def claim_9_1 : Prop :=
  ∀ (K X V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (φ : X → V) (A B : Set X) (T : V →ₗ[K] W),
    let P := Submodule.span K (φ '' A)
    let Q := Submodule.span K (φ '' B)
    let R := Submodule.span K (φ '' (A ∩ B))
    let N := LinearMap.ker T
    let D := (N ⊓ P) ⊔ (N ⊓ Q)
    ∃ (ι : (↥(N ⊓ (P ⊓ Q)) ⧸ (N ⊓ R).submoduleOf (N ⊓ (P ⊓ Q))) →ₗ[K] Ob P Q R)
      (f : Ob P Q R →ₗ[K] Ob (P.map T) (Q.map T) (R.map T))
      (g : Ob (P.map T) (Q.map T) (R.map T) →ₗ[K] (↥(N ⊓ (P ⊔ Q)) ⧸ D.submoduleOf (N ⊓ (P ⊔ Q)))),
      (∀ n (h : n ∈ N ⊓ (P ⊓ Q)), ι (Submodule.Quotient.mk ⟨n, h⟩) =
        Submodule.Quotient.mk ⟨n, h.2⟩) ∧
      (∀ i (h : i ∈ P ⊓ Q) (h' : T i ∈ P.map T ⊓ Q.map T), f (Submodule.Quotient.mk ⟨i, h⟩) =
        Submodule.Quotient.mk ⟨T i, h'⟩) ∧
      (∀ p ∈ P, ∀ q ∈ Q, T p = T q → ∀ (h : T p ∈ P.map T ⊓ Q.map T) (h' : p - q ∈ N ⊓ (P ⊔ Q)),
        g (Submodule.Quotient.mk ⟨T p, h⟩) = Submodule.Quotient.mk ⟨p - q, h'⟩) ∧
      Function.Injective ι ∧ Function.Exact ι f ∧ Function.Exact f g ∧ Function.Surjective g ∧
      (FiniteDimensional K V →
        (Module.finrank K (Ob (P.map T) (Q.map T) (R.map T)) : ℤ) =
          Module.finrank K (Ob P Q R) -
          Module.finrank K (↥(N ⊓ (P ⊓ Q)) ⧸ (N ⊓ R).submoduleOf (N ⊓ (P ⊓ Q))) +
          Module.finrank K (↥(N ⊓ (P ⊔ Q)) ⧸ D.submoduleOf (N ⊓ (P ⊔ Q))))

/-- **Proposition 9.2.** -/
def claim_9_2 : Prop :=
  ∀ (K X₁ X₂ V₁ V₂ : Type) [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
    [Module K V₂] (φ₁ : X₁ → V₁) (φ₂ : X₂ → V₂) (A₁ B₁ : Set X₁) (A₂ B₂ : Set X₂),
    let φ₁₂ : X₁ × X₂ → V₁ ⊗[K] V₂ := fun x => φ₁ x.1 ⊗ₜ φ₂ x.2
    let P₁ := Submodule.span K (φ₁ '' A₁)
    let Q₁ := Submodule.span K (φ₁ '' B₁)
    let R₁ := Submodule.span K (φ₁ '' (A₁ ∩ B₁))
    let P₂ := Submodule.span K (φ₂ '' A₂)
    let Q₂ := Submodule.span K (φ₂ '' B₂)
    let R₂ := Submodule.span K (φ₂ '' (A₂ ∩ B₂))
    let P₁₂ := Submodule.span K (φ₁₂ '' (A₁ ×ˢ A₂))
    let Q₁₂ := Submodule.span K (φ₁₂ '' (B₁ ×ˢ B₂))
    let R₁₂ := Submodule.span K (φ₁₂ '' ((A₁ ×ˢ A₂) ∩ (B₁ ×ˢ B₂)))
    ∃ (ι : ↥R₁ ⊗[K] Ob P₂ Q₂ R₂ →ₗ[K] Ob P₁₂ Q₁₂ R₁₂)
      (θ : Ob P₁₂ Q₁₂ R₁₂ →ₗ[K] Ob P₁ Q₁ R₁ ⊗[K] ↥(P₂ ⊓ Q₂)),
      (∀ (r : R₁) (i : ↥(P₂ ⊓ Q₂)) (h : (r : V₁) ⊗ₜ[K] (i : V₂) ∈ P₁₂ ⊓ Q₁₂),
        ι (r ⊗ₜ Submodule.Quotient.mk i) = Submodule.Quotient.mk ⟨_, h⟩) ∧
      (∀ (i₁ : ↥(P₁ ⊓ Q₁)) (i₂ : ↥(P₂ ⊓ Q₂)) (h : (i₁ : V₁) ⊗ₜ[K] (i₂ : V₂) ∈ P₁₂ ⊓ Q₁₂),
        θ (Submodule.Quotient.mk ⟨_, h⟩) = Submodule.Quotient.mk i₁ ⊗ₜ i₂) ∧
      Function.Injective ι ∧ Function.Exact ι θ ∧ Function.Surjective θ

/-- `cone φ(A)`. -/
def coneOf {X V : Type} [AddCommGroup V] [Module ℝ V] (φ : X → V) (A : Set X) :
    PointedCone ℝ V := Submodule.span {c : ℝ // 0 ≤ c} (φ '' A)

/-- **Proposition 9.3.** -/
def claim_9_3 : Prop :=
  ∀ (X V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (φ : X → V)
    (A B : Set X) (ℓ : V →ₗ[ℝ] ℝ), (∀ a ∈ A, ℓ (φ a) = 0) → (∀ b ∈ B \ A, 0 < ℓ (φ b)) →
    coneOf φ A ⊓ coneOf φ B = coneOf φ (A ∩ B) ∧
    ∀ T : V →ₗ[ℝ] W, LinearMap.ker T ≤ LinearMap.ker ℓ →
      coneOf (T ∘ φ) A ⊓ coneOf (T ∘ φ) B = coneOf (T ∘ φ) (A ∩ B)

/-! ### Marginals of code-supported operators -/

/-- Binary words. -/
abbrev Wd (n : ℕ) : Type := Fin n → ZMod 2

/-- `|supp a ∪ supp b|`. -/
def jointWt {n : ℕ} (a b : Wd n) : ℕ := (Finset.univ.filter fun i => a i ≠ 0 ∨ b i ≠ 0).card

/-- The marginal `Tr_{S^c} X` of an operator on the code space of `C`, extended linearly from the
rule for the matrix units `|x⟩⟨y|`. -/
noncomputable def codeMarg {n : ℕ} (C : Submodule (ZMod 2) (Wd n)) (S : Finset (Fin n))
    (X : Matrix C C ℂ) : Matrix (S → ZMod 2) (S → ZMod 2) ℂ :=
  by classical exact Matrix.of fun u v => ∑ x : C, ∑ y : C,
    if (∀ i : S, x.1 i = u i) ∧ (∀ i : S, y.1 i = v i) ∧ ∀ i ∉ S, x.1 i = y.1 i then X x y else 0

/-- The subsets of at most `k` sites. -/
abbrev Small (n k : ℕ) : Type := {S : Finset (Fin n) // S.card ≤ k}

/-- `M_k`: all marginals on at most `k` sites. -/
noncomputable def Mk {n : ℕ} (C : Submodule (ZMod 2) (Wd n)) (k : ℕ) :
    Matrix C C ℂ →ₗ[ℂ] ((S : Small n k) → Matrix (S.1 → ZMod 2) (S.1 → ZMod 2) ℂ) where
  toFun X := fun S => codeMarg C S.1 X
  map_add' X Y := by
    classical
    funext S u v
    show codeMarg C S.1 (X + Y) u v = codeMarg C S.1 X u v + codeMarg C S.1 Y u v
    simp only [codeMarg, Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> first | rfl | simp
  map_smul' c X := by
    classical
    funext S u v
    show codeMarg C S.1 (c • X) u v = c • codeMarg C S.1 X u v
    simp only [codeMarg, Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> first | rfl | simp

/-- The cosets `C/U`. -/
abbrev Cosets {n : ℕ} (C U : Submodule (ZMod 2) (Wd n)) : Type := C ⧸ U.submoduleOf C

/-- `P_γ X P_γ`. -/
noncomputable def pinch {n : ℕ} (C U : Submodule (ZMod 2) (Wd n)) (γ : Cosets C U) :
    Matrix C C ℂ →ₗ[ℂ] Matrix C C ℂ where
  toFun X := by classical exact Matrix.of fun x y =>
    if Submodule.Quotient.mk x = γ ∧ Submodule.Quotient.mk y = γ then X x y else 0
  map_add' X Y := by
    classical
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> first | rfl | simp
  map_smul' c X := by
    classical
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> first | rfl | simp

/-- `M_{k,U}`: the marginals after projecting on each coset, with the coset recorded. -/
noncomputable def MkU {n : ℕ} (C U : Submodule (ZMod 2) (Wd n)) (k : ℕ) :
    Matrix C C ℂ →ₗ[ℂ]
      (Cosets C U → (S : Small n k) → Matrix (S.1 → ZMod 2) (S.1 → ZMod 2) ℂ) :=
  LinearMap.pi fun γ => (Mk C k).comp (pinch C U γ)

/-- The characters `x ↦ (-1)^{a·x}` of `V` with `|supp a ∪ supp b| ≤ k`. -/
def goodChars {n : ℕ} (V : Submodule (ZMod 2) (Wd n)) (k : ℕ) (b : Wd n) : Set (AddChar V ℂ) :=
  {χ | ∃ a : Wd n, jointWt a b ≤ k ∧ ∀ x : V, χ x = (-1) ^ (∑ i, a i * x.1 i : ZMod 2).val}

/-- `n_k^V(b)`. -/
noncomputable def nChar {n : ℕ} (V : Submodule (ZMod 2) (Wd n)) (k : ℕ) (b : Wd n) : ℕ :=
  (goodChars V k b).ncard

/-- Complex rank of a linear map. -/
noncomputable def cRank {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (M : E →ₗ[ℂ] F) : ℕ := Module.finrank ℂ (LinearMap.range M)

/-- Real rank of the restriction of a linear map to the Hermitian operators. -/
noncomputable def hRank {D F : Type} [AddCommGroup F] [Module ℂ F]
    (M : Matrix D D ℂ →ₗ[ℂ] F) : ℕ :=
  letI : Module ℝ F := Module.complexToReal F
  Module.finrank ℝ ((selfAdjoint.submodule ℝ (Matrix D D ℂ)).map (M.restrictScalars ℝ))

/-- **Theorem 9.4.** -/
def claim_9_4 : Prop :=
  ∀ (n : ℕ) (C U : Submodule (ZMod 2) (Wd n)) (k : ℕ), U ≤ C →
    let m : ℕ := Nat.card (Cosets C U)
    let gain : ℤ := ∑ᶠ b ∈ (U : Set (Wd n)), ((m : ℤ) * nChar U k b - nChar C k b)
    let loss : ℕ := ∑ᶠ b ∈ (C : Set (Wd n)) \ U, nChar C k b
    cRank (Mk C k) = ∑ᶠ b ∈ (C : Set (Wd n)), nChar C k b ∧
    cRank (MkU C U k) = m * ∑ᶠ b ∈ (U : Set (Wd n)), nChar U k b ∧
    cRank ((Mk C k).prod (MkU C U k)) = m * ∑ᶠ b ∈ (U : Set (Wd n)), nChar U k b + loss ∧
    cRank ((Mk C k).prod (MkU C U k)) = cRank (MkU C U k) + loss ∧
    (cRank ((Mk C k).prod (MkU C U k)) : ℤ) = cRank (Mk C k) + gain ∧
    gain - loss = (cRank (MkU C U k) : ℤ) - cRank (Mk C k) ∧
    hRank (Mk C k) = cRank (Mk C k) ∧ hRank (MkU C U k) = cRank (MkU C U k) ∧
    hRank ((Mk C k).prod (MkU C U k)) = cRank ((Mk C k).prod (MkU C U k))

/-- The subcode of Example 9.5, spanned by `(1,0)`. -/
def exU : Submodule (ZMod 2) (Wd 2) where
  carrier := {x | x 1 = 0}
  add_mem' h1 h2 := by simp_all
  zero_mem' := rfl
  smul_mem' c x h := by simp_all

/-- **Example 9.5.** -/
def claim_9_5 : Prop :=
  exU = Submodule.span (ZMod 2) {![1, 0]} ∧ Nat.card (Cosets ⊤ exU) = 2 ∧
  nChar (⊤ : Submodule (ZMod 2) (Wd 2)) 1 ![0, 0] = 3 ∧
  nChar (⊤ : Submodule (ZMod 2) (Wd 2)) 1 ![1, 0] = 2 ∧
  nChar (⊤ : Submodule (ZMod 2) (Wd 2)) 1 ![0, 1] = 2 ∧
  nChar (⊤ : Submodule (ZMod 2) (Wd 2)) 1 ![1, 1] = 0 ∧
  nChar exU 1 ![0, 0] = 2 ∧ nChar exU 1 ![1, 0] = 2 ∧
  cRank (Mk (⊤ : Submodule (ZMod 2) (Wd 2)) 1) = 7 ∧ cRank (MkU ⊤ exU 1) = 8 ∧
  cRank ((Mk ⊤ 1).prod (MkU ⊤ exU 1)) = 10

/-- **Example 9.6.** -/
def claim_9_6 : Prop :=
  ∀ (n : ℕ) (C U : Submodule (ZMod 2) (Wd n)), U ≤ C →
    (∀ (V : Submodule (ZMod 2) (Wd n)), nChar V 0 0 = 1 ∧ ∀ b, b ≠ 0 → nChar V 0 b = 0) ∧
    cRank (Mk C 0) = 1 ∧ cRank (MkU C U 0) = Nat.card (Cosets C U) ∧
    cRank ((Mk C 0).prod (MkU C U 0)) = Nat.card (Cosets C U)

end Nightfall.Realization
