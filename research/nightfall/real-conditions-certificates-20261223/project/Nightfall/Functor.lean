import Nightfall.TransversalLaw

/-!
# Monoidal functoriality (v3.1 Proposition 4.8) and monotonicity along nested codes
(Corollary 3.8 (1), first inclusion)

A morphism `(f, F) : (A, Φ) → (A', Φ')` is a polynomial map `f` of parameter spaces with
`f(A) ⊆ A'` and a coordinatewise map of code spaces, `F(z)_i = g_i(z_{τ(i)})` with `τ`
injective and `g_i` univariate, such that `F ∘ Φ = Φ' ∘ f`.

* `obstruction_pullback` (**Proposition 4.8**, functoriality): `f^* J_r(A') ⊆ J_r(A)` for
  every `r`. The monoidal structure maps are the composition law (`obstruction_block`) and
  Corollary 4.10 (`obstruction_multi`).
* `obstruction_mono_code` (**Corollary 3.8 (1)**, first inclusion): if every coordinate of `Φ` is
  a coordinate of `Φ'` (as for nested evaluation codes, `Φ_P = π ∘ Φ_{P+1}`), then
  `J_r(A; Φ) ⊆ J_r(A; Φ')`.
-/

open MvPolynomial Nightfall.Recoverability Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.Calculus

variable {K : Type} [Field K] [DecidableEq K]

section Functor

variable {α α' ι ι' : Type} [Fintype ι] [Fintype ι']

/-- The coordinatewise map `F(z)_i = g_i(z_{τ i})` on points. -/
noncomputable def coordMap (τ : ι' → ι) (g : ι' → Polynomial K) (z : ι → K) : ι' → K :=
  fun i => (g i).eval (z (τ i))

/-- Its pullback `F^*`, `X_i ↦ g_i(X_{τ i})`. -/
noncomputable def coordPull (τ : ι' → ι) (g : ι' → Polynomial K) :
    MvPolynomial ι' K →ₐ[K] MvPolynomial ι K :=
  aeval fun i => Polynomial.aeval (X (τ i)) (g i)

theorem eval_polyAeval {β : Type} (z : β → K) (q : MvPolynomial β K) (p : Polynomial K) :
    eval z (Polynomial.aeval q p) = p.eval (eval z q) := by
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := K) z) q p
  exact this.symm

theorem eval_coordPull (τ : ι' → ι) (g : ι' → Polynomial K) (z : ι → K) (G : MvPolynomial ι' K) :
    eval z (coordPull τ g G) = eval (coordMap τ g z) G := by
  rw [coordPull, eval_aeval_mv]
  have : (fun k => eval z (Polynomial.aeval (X (τ k)) (g k))) = coordMap τ g z := by
    funext i; rw [eval_polyAeval, eval_X]; rfl
  rw [this]

theorem hamming_coordMap_le {τ : ι' → ι} (hτ : Function.Injective τ) (g : ι' → Polynomial K)
    (z y : ι → K) : hamming (coordMap τ g z) (coordMap τ g y) ≤ hamming z y := by
  classical
  rw [hamming_eq_card, hamming_eq_card]
  refine Finset.card_le_card_of_injOn τ (fun i hi => ?_) (fun i _ j _ h => hτ h)
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
  intro h
  exact hi (by simp [coordMap, h])

/-- **Proposition 4.8 (functoriality).** For a morphism `(f, F)` of edit systems,
`f^* J_r(A'; Φ') ⊆ J_r(A; Φ)`. Here `f` is given by its coordinate polynomials
`fp : α' → K[α]`. -/
theorem obstruction_pullback (φ : ι → MvPolynomial α K) (φ' : ι' → MvPolynomial α' K)
    (fp : α' → MvPolynomial α K) (τ : ι' → ι) (hτ : Function.Injective τ) (g : ι' → Polynomial K)
    (hcomm : ∀ i, Polynomial.aeval (φ (τ i)) (g i) = aeval fp (φ' i))
    (A : Set (α → K)) (A' : Set (α' → K)) (hA : ∀ a ∈ A, (fun j => eval a (fp j)) ∈ A')
    (r : ℕ) : Ideal.map (aeval fp) (obstruction φ' A' r) ≤ obstruction φ A r := by
  -- `F` carries encoded points to encoded points
  have henc : ∀ a, coordMap τ g (encode φ a) = encode φ' (fun j => eval a (fp j)) := by
    intro a
    funext i
    have := congrArg (eval a) (hcomm i)
    rw [eval_aeval_mv, eval_polyAeval] at this
    simp only [coordMap, encode]
    rw [this]
  -- `F(Z_r(A)) ⊆ Z_r(A')`, so `F^* I(Z_r(A')) ⊆ I(Z_r(A))`
  have hZ : ∀ G ∈ vanishingIdeal (editChain (encode φ' '' A') r),
      coordPull τ g G ∈ vanishingIdeal (editChain (encode φ '' A) r) := by
    intro G hG
    rw [mem_vanishingIdeal] at hG ⊢
    intro z hz
    rw [eval_coordPull]
    refine hG _ ?_
    cases r with
    | zero => exact absurd hz (Set.notMem_empty z)
    | succ s =>
      obtain ⟨y, ⟨a, ha, rfl⟩, hd⟩ := hz
      exact ⟨_, ⟨_, hA a ha, rfl⟩, by
        rw [← henc]; exact le_trans (hamming_coordMap_le hτ g z _) hd⟩
  -- `Φ^* F^* = f^* Φ'^*`
  have hcompo : (aeval fp).comp (aeval φ') = (aeval φ).comp (coordPull τ g) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, coordPull]
    rw [← hcomm i, ← Polynomial.aeval_algHom_apply, aeval_X]
  rw [obstruction, obstruction, map_map_algHom, hcompo, ← map_map_algHom]
  exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr fun G hG => hZ G hG)

/-- **Corollary 3.8 (1), first inclusion.** If every coordinate of `Φ` is a coordinate of
`Φ'` (`φ i = φ' (e i)` with `e` injective), then `J_r(A; Φ) ⊆ J_r(A; Φ')`. -/
theorem obstruction_mono_code {α : Type} (φ : ι → MvPolynomial α K) (φ' : ι' → MvPolynomial α K)
    (e : ι → ι') (he : Function.Injective e) (hφ : ∀ i, φ i = φ' (e i)) (A : Set (α → K))
    (r : ℕ) : obstruction φ A r ≤ obstruction φ' A r := by
  have := obstruction_pullback φ' φ (fun j => X j) e he (fun _ => Polynomial.X)
    (fun i => by simp [hφ i]) A A (fun a ha => by simpa using ha) r
  have hid : (aeval (R := K) fun j : α => (X j : MvPolynomial α K)) = AlgHom.id K _ :=
    MvPolynomial.algHom_ext fun j => by simp
  rw [hid] at this
  simpa using this

end Functor

end Nightfall.Calculus
