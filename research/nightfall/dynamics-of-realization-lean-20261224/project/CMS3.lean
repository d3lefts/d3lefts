import DRS9

/-! # Monograph Section 3: the calculus of realization obstructions (statements)

Proposition 3.5 is not formalized. -/

open scoped TensorProduct

namespace Nightfall.Monograph

open Nightfall.Realization

section Defs
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The map `T̄` of obstructions induced by a linear map, `i + R ↦ T i + R'`. -/
def obMap (T : V →ₗ[K] W) {P Q R : Submodule K V} {P' Q' R' : Submodule K W}
    (hP : P.map T ≤ P') (hQ : Q.map T ≤ Q') (hR : R.map T ≤ R') : Ob P Q R →ₗ[K] Ob P' Q' R' :=
  Submodule.mapQ _ _ (T.restrict (p := P ⊓ Q) (q := P' ⊓ Q') fun x hx =>
    ⟨hP ⟨x, hx.1, rfl⟩, hQ ⟨x, hx.2, rfl⟩⟩) fun x h => hR ⟨x, h, rfl⟩

/-- `a_T`. -/
noncomputable def annih (T : V →ₗ[K] W) (P Q R : Submodule K V) : ℤ :=
  Module.finrank K ↥(LinearMap.ker T ⊓ (P ⊓ Q)) - Module.finrank K ↥(LinearMap.ker T ⊓ R)

/-- `b_T`. -/
noncomputable def creat (T : V →ₗ[K] W) (P Q : Submodule K V) : ℤ :=
  Module.finrank K ↥(LinearMap.ker T ⊓ (P ⊔ Q)) -
    Module.finrank K ↥((LinearMap.ker T ⊓ P) ⊔ (LinearMap.ker T ⊓ Q))

/-- `S / D`, for subspaces `D` and `S`. -/
abbrev QuotBy (D S : Submodule K V) : Type := ↥S ⧸ D.submoduleOf S

/-- The class of an element of `S` in `S / D`. -/
def qmk (D S : Submodule K V) (x : V) (h : x ∈ S) : QuotBy D S := Submodule.Quotient.mk ⟨x, h⟩

/-- `N_φ(A)`: the linear relations among the features of `A`. -/
noncomputable def relOn {X : Type} (φ : X → V) (A : Set X) : Submodule K (X →₀ K) :=
  LinearMap.ker (Finsupp.linearCombination K φ) ⊓ Finsupp.supported K K A

end Defs

/-- **Section 3.1.** The relation-space description of the obstruction. -/
def claim_3_relations : Prop :=
  ∀ (K X V : Type) [Field K] [AddCommGroup V] [Module K V] (φ : X → V) (A B : Set X),
    let P := Submodule.span K (φ '' A)
    let Q := Submodule.span K (φ '' B)
    let R := Submodule.span K (φ '' (A ∩ B))
    ∃ e : Ob P Q R ≃ₗ[K] QuotBy (relOn (K := K) φ A ⊔ relOn φ B) (relOn φ (A ∪ B)),
      ∀ a ∈ Finsupp.supported K K A, ∀ b ∈ Finsupp.supported K K B,
        ∀ (h : Finsupp.linearCombination K φ a ∈ P ⊓ Q) (h' : a - b ∈ relOn (K := K) φ (A ∪ B)),
          e (Submodule.Quotient.mk ⟨_, h⟩) = qmk _ _ (a - b) h'

/-- **Theorem 3.1**, for any subspaces `R ≤ P ⊓ Q`. The first clause says that spans of features
are carried to spans of the transformed features. -/
def claim_3_1 : Prop :=
  ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : V →ₗ[K] W),
    (∀ (X : Type) (φ : X → V) (A : Set X),
      (Submodule.span K (φ '' A)).map T = Submodule.span K ((T ∘ φ) '' A)) ∧
    ∀ P Q R : Submodule K V, R ≤ P ⊓ Q →
      let N := LinearMap.ker T
      let D := (N ⊓ P) ⊔ (N ⊓ Q)
      let f : Ob P Q R →ₗ[K] Ob (P.map T) (Q.map T) (R.map T) := obMap T le_rfl le_rfl le_rfl
      (∃ (ι : (↥(N ⊓ (P ⊓ Q)) ⧸ (N ⊓ R).submoduleOf (N ⊓ (P ⊓ Q))) →ₗ[K] Ob P Q R)
        (g : Ob (P.map T) (Q.map T) (R.map T) →ₗ[K]
          (↥(N ⊓ (P ⊔ Q)) ⧸ D.submoduleOf (N ⊓ (P ⊔ Q)))),
        (∀ n (h : n ∈ N ⊓ (P ⊓ Q)), ι (Submodule.Quotient.mk ⟨n, h⟩) =
          Submodule.Quotient.mk ⟨n, h.2⟩) ∧
        (∀ p ∈ P, ∀ q ∈ Q, T p = T q → ∀ (h : T p ∈ P.map T ⊓ Q.map T)
          (h' : p - q ∈ N ⊓ (P ⊔ Q)),
          g (Submodule.Quotient.mk ⟨T p, h⟩) = Submodule.Quotient.mk ⟨p - q, h'⟩) ∧
        Function.Injective ι ∧ Function.Exact ι f ∧ Function.Exact f g ∧ Function.Surjective g) ∧
      (Function.Bijective f ↔
        Subsingleton (↥(N ⊓ (P ⊓ Q)) ⧸ (N ⊓ R).submoduleOf (N ⊓ (P ⊓ Q))) ∧
        Subsingleton (↥(N ⊓ (P ⊔ Q)) ⧸ D.submoduleOf (N ⊓ (P ⊔ Q)))) ∧
      (FiniteDimensional K V →
        (Module.finrank K (Ob (P.map T) (Q.map T) (R.map T)) : ℤ) =
          Module.finrank K (Ob P Q R) - annih T P Q R + creat T P Q) ∧
      (Disjoint N (P ⊔ Q) → annih T P Q R = 0 ∧ creat T P Q = 0)

section Example
variable (K : Type) [Field K]

/-- The two lines and the maps of Example 3.2. -/
def ln₁ : Submodule K (K × K) := Submodule.span K {(1, 0)}
def ln₂ : Submodule K (K × K) := Submodule.span K {(0, 1)}
def addT : K × K →ₗ[K] K := LinearMap.fst K K K + LinearMap.snd K K K
def sndT : K × K →ₗ[K] K := LinearMap.snd K K K

end Example

/-- **Example 3.2.** Creation, annihilation, and their direct sum, where one obstruction is killed
and another is created. -/
def claim_3_2 : Prop :=
  ∀ (K : Type) [Field K],
    (Module.finrank K (Ob (ln₁ K) (ln₂ K) ⊥) = 0 ∧
      Module.finrank K (Ob ((ln₁ K).map (addT K)) ((ln₂ K).map (addT K))
        ((⊥ : Submodule K (K × K)).map (addT K))) = 1 ∧
      annih (addT K) (ln₁ K) (ln₂ K) ⊥ = 0 ∧ creat (addT K) (ln₁ K) (ln₂ K) = 1) ∧
    (Module.finrank K (Ob (ln₁ K) (ln₁ K) ⊥) = 1 ∧
      Module.finrank K (Ob ((ln₁ K).map (sndT K)) ((ln₁ K).map (sndT K))
        ((⊥ : Submodule K (K × K)).map (sndT K))) = 0 ∧
      annih (sndT K) (ln₁ K) (ln₁ K) ⊥ = 1 ∧ creat (sndT K) (ln₁ K) (ln₁ K) = 0) ∧
    let T := (addT K).prodMap (sndT K)
    let P := (ln₁ K).prod (ln₁ K)
    let Q := (ln₂ K).prod (ln₁ K)
    Module.finrank K (Ob P Q ⊥) = 1 ∧
      Module.finrank K (Ob (P.map T) (Q.map T) ((⊥ : Submodule K _).map T)) = 1 ∧
      annih T P Q ⊥ = 1 ∧ creat T P Q = 1 ∧
      (obMap T le_rfl le_rfl le_rfl :
        Ob P Q ⊥ →ₗ[K] Ob (P.map T) (Q.map T) ((⊥ : Submodule K _).map T)) = 0

/-- The composite of the first `j` transformations of a chain. -/
def stage {K : Type} [Field K] {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    (T : ∀ j, V j →ₗ[K] V (j + 1)) : ∀ j, V 0 →ₗ[K] V j
  | 0 => LinearMap.id
  | j + 1 => (T j).comp (stage T j)

/-- **Corollary 3.3.** -/
def claim_3_3 : Prop :=
  (∀ (K : Type) [Field K] (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)] (T : ∀ j, V j →ₗ[K] V (j + 1)) (P Q R : Submodule K (V 0)),
    R ≤ P ⊓ Q → ∀ t : ℕ,
      (Module.finrank K (Ob (P.map (stage T t)) (Q.map (stage T t)) (R.map (stage T t))) : ℤ) =
        Module.finrank K (Ob P Q R) + ∑ j ∈ Finset.range t,
          (creat (T j) (P.map (stage T j)) (Q.map (stage T j)) -
            annih (T j) (P.map (stage T j)) (Q.map (stage T j)) (R.map (stage T j)))) ∧
  ∀ (K V W Z : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] (T : V →ₗ[K] W) (S : W →ₗ[K] Z) (P Q R : Submodule K V)
    (h1 : P.map (S.comp T) ≤ (P.map T).map S) (h2 : Q.map (S.comp T) ≤ (Q.map T).map S)
    (h3 : R.map (S.comp T) ≤ (R.map T).map S),
    (obMap (S.comp T) h1 h2 h3 : Ob P Q R →ₗ[K] _) =
      (obMap S le_rfl le_rfl le_rfl).comp (obMap T le_rfl le_rfl le_rfl)

/-- **Proposition 3.4.** The exact sequence and the dimension. -/
def claim_3_4 : Prop :=
  claim_9_2 ∧
  ∀ (K X₁ X₂ V₁ V₂ : Type) [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
    [Module K V₂] [FiniteDimensional K V₁] [FiniteDimensional K V₂] (φ₁ : X₁ → V₁) (φ₂ : X₂ → V₂)
    (A₁ B₁ : Set X₁) (A₂ B₂ : Set X₂),
    let φ₁₂ : X₁ × X₂ → V₁ ⊗[K] V₂ := fun x => φ₁ x.1 ⊗ₜ φ₂ x.2
    let r₁ := Module.finrank K ↥(Submodule.span K (φ₁ '' (A₁ ∩ B₁)))
    let r₂ := Module.finrank K ↥(Submodule.span K (φ₂ '' (A₂ ∩ B₂)))
    let o₁ := Module.finrank K (Ob (Submodule.span K (φ₁ '' A₁)) (Submodule.span K (φ₁ '' B₁))
      (Submodule.span K (φ₁ '' (A₁ ∩ B₁))))
    let o₂ := Module.finrank K (Ob (Submodule.span K (φ₂ '' A₂)) (Submodule.span K (φ₂ '' B₂))
      (Submodule.span K (φ₂ '' (A₂ ∩ B₂))))
    Module.finrank K (Ob (Submodule.span K (φ₁₂ '' (A₁ ×ˢ A₂)))
      (Submodule.span K (φ₁₂ '' (B₁ ×ˢ B₂)))
      (Submodule.span K (φ₁₂ '' ((A₁ ×ˢ A₂) ∩ (B₁ ×ˢ B₂))))) = r₁ * o₂ + o₁ * r₂ + o₁ * o₂

/-- **Section 3.3.** The functional that separates one alternative certifies that positive
obstructions stay absent under every interface through which it factors. -/
def claim_3_certificate : Prop := claim_9_3

end Nightfall.Monograph
