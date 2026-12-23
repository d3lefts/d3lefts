import Nightfall.Multiplicity

/-!
# Orders along encoded arcs (frozen edition, Corollary 2.6 and Theorem 2.8)

An arc `γ` based at `a₀` is represented by its pullback homomorphism
`γ^* : K[a] → K⟦ε⟧` (for a real analytic arc, `f ↦` the Taylor series of
`f ∘ γ` at `0`). The order of an ideal along the arc is the least order of
its elements:

  `idealOrder γ^* J = min_{f ∈ J} ord_0 (f ∘ γ)`.

`α = idealOrder γ^* I(A)` and `e_r = idealOrder (γ^* ∘ Φ^*) I(Z_r)`.
-/

open scoped BigOperators
open MvPolynomial

namespace Nightfall.Recoverability

variable {K : Type*} [Field K]

section IdealOrder
variable {R : Type*} [CommRing R]

/-- The least order of the elements of an ideal along an arc. -/
noncomputable def idealOrder (ψ : R →+* PowerSeries K) (J : Ideal R) : ℕ∞ :=
  sInf ((fun f => (ψ f).order) '' (J : Set R))

theorem idealOrder_le (ψ : R →+* PowerSeries K) {J : Ideal R} {f : R} (hf : f ∈ J) :
    idealOrder ψ J ≤ (ψ f).order :=
  sInf_le ⟨f, hf, rfl⟩

theorem le_idealOrder (ψ : R →+* PowerSeries K) {J : Ideal R} {n : ℕ∞}
    (h : ∀ f ∈ J, n ≤ (ψ f).order) : n ≤ idealOrder ψ J := by
  apply le_sInf
  rintro _ ⟨f, hf, rfl⟩
  exact h f hf

theorem idealOrder_attained (ψ : R →+* PowerSeries K) (J : Ideal R) :
    ∃ f ∈ J, (ψ f).order = idealOrder ψ J := by
  have : idealOrder ψ J ∈ (fun f => (ψ f).order) '' (J : Set R) :=
    csInf_mem ⟨_, ⟨0, J.zero_mem, rfl⟩⟩
  obtain ⟨f, hf, e⟩ := this
  exact ⟨f, hf, e⟩

/-- A smaller ideal has larger order. -/
theorem idealOrder_anti (ψ : R →+* PowerSeries K) {J J' : Ideal R} (h : J ≤ J') :
    idealOrder ψ J' ≤ idealOrder ψ J :=
  le_idealOrder ψ fun _ hf => idealOrder_le ψ (h hf)

/-- If `J^n ⊆ J'` then the order of `J'` is at most `n` times that of `J`. -/
theorem idealOrder_le_of_pow_le (ψ : R →+* PowerSeries K) {J J' : Ideal R} {n : ℕ}
    (h : J ^ n ≤ J') : idealOrder ψ J' ≤ n * idealOrder ψ J := by
  obtain ⟨f, hf, e⟩ := idealOrder_attained ψ J
  calc idealOrder ψ J' ≤ (ψ (f ^ n)).order := idealOrder_le ψ (h (Ideal.pow_mem_pow hf n))
    _ = n * idealOrder ψ J := by
      rw [map_pow, PowerSeries.order_pow, e, nsmul_eq_mul]

/-- The order of `(x)^n` is `n` times the order of `x`. -/
theorem idealOrder_span_pow (ψ : R →+* PowerSeries K) (x : R) (n : ℕ) :
    idealOrder ψ (Ideal.span {x} ^ n) = n * (ψ x).order := by
  rw [Ideal.span_singleton_pow]
  apply le_antisymm
  · have := idealOrder_le ψ (Ideal.mem_span_singleton_self (x ^ n))
    rwa [map_pow, PowerSeries.order_pow, nsmul_eq_mul] at this
  · apply le_idealOrder
    intro f hf
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    rw [map_mul, PowerSeries.order_mul, map_pow, PowerSeries.order_pow, nsmul_eq_mul]
    exact le_add_self

theorem idealOrder_comp_surjective {S : Type*} [CommRing S] (ψ : R →+* PowerSeries K)
    (φ : S →+* R) (hφ : Function.Surjective φ) (J : Ideal S) :
    idealOrder (ψ.comp φ) J = idealOrder ψ (J.map φ) := by
  unfold idealOrder
  congr 1
  ext n
  simp only [Set.mem_image, SetLike.mem_coe, RingHom.comp_apply]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨φ f, Ideal.mem_map_of_mem φ hf, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).mp hy
    exact ⟨f, hf, rfl⟩

end IdealOrder

variable {I : Type*} [Fintype I] [DecidableEq I] [Infinite K]

/-- Lifted order `e_r` along the encoded arc `Φ ∘ γ`. -/
noncomputable def liftedOrder {p : ℕ} (ψ : MvPolynomial (Fin p) K →+* PowerSeries K)
    (t : I → K) (A : Set (Fin p → K)) (r : ℕ) : ℕ∞ :=
  idealOrder (ψ.comp (codePullback p t)) (vanishingIdeal (cappedNeighborhood t A (r - 1)))

theorem liftedOrder_eq {p : ℕ} (ψ : MvPolynomial (Fin p) K →+* PowerSeries K)
    (t : I → K) (ht : Function.Injective t) (hp : p ≤ Fintype.card I)
    (A : Set (Fin p → K)) (r : ℕ) :
    liftedOrder ψ t A r = idealOrder ψ (restrictedIdeal p t A r) :=
  idealOrder_comp_surjective ψ _ (codePullback_surjective t ht hp) _

/-- **Corollary 2.6.** `α ≤ e_r ≤ (P choose r-1) α`, for `1 ≤ r ≤ m`, with
`P = p + m - 1` distinct nodes. -/
theorem arc_order_sandwich {p m r : ℕ} (ψ : MvPolynomial (Fin p) K →+* PowerSeries K)
    (t : I → K) (ht : Function.Injective t) (hlen : Fintype.card I = p + m - 1)
    (hr1 : 1 ≤ r) (hrm : r ≤ m) (A : Set (Fin p → K)) :
    idealOrder ψ (vanishingIdeal A) ≤ liftedOrder ψ t A r ∧
      liftedOrder ψ t A r ≤
        ((Fintype.card I).choose (r - 1) : ℕ∞) * idealOrder ψ (vanishingIdeal A) := by
  have hp : p ≤ Fintype.card I := by omega
  rw [liftedOrder_eq ψ t ht hp]
  exact ⟨idealOrder_anti ψ (restricted_le_vanishing t A r),
    by exact_mod_cast idealOrder_le_of_pow_le ψ (pow_le_restricted t ht hlen hr1 hrm A)⟩

/-- **Corollary 2.6**, `e_1 = α`. -/
theorem arc_order_one {p m : ℕ} (ψ : MvPolynomial (Fin p) K →+* PowerSeries K)
    (t : I → K) (ht : Function.Injective t) (hlen : Fintype.card I = p + m - 1)
    (hm : 1 ≤ m) (A : Set (Fin p → K)) :
    liftedOrder ψ t A 1 = idealOrder ψ (vanishingIdeal A) := by
  obtain ⟨h1, h2⟩ := arc_order_sandwich ψ t ht hlen le_rfl hm A
  simp at h2
  exact le_antisymm h2 h1

variable [CharZero K]

/-- **Theorem 2.8, orders.** `r α ≤ e_r ≤ (P choose r-1) α` for a hypersurface
with `I(A) = (g)`, `g` irreducible, and `α = ord_0 (g ∘ γ)`. -/
theorem hypersurface_order_bounds {p m r : ℕ}
    (ψ : MvPolynomial (Fin p) K →+* PowerSeries K) (t : I → K) (ht : Function.Injective t)
    (hlen : Fintype.card I = p + m - 1) (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (A : Set (Fin p → K)) {g : MvPolynomial (Fin p) K} (hg : Irreducible g)
    (hA : vanishingIdeal A = Ideal.span {g}) :
    (r : ℕ∞) * (ψ g).order ≤ liftedOrder ψ t A r ∧
      liftedOrder ψ t A r ≤ ((Fintype.card I).choose (r - 1) : ℕ∞) * (ψ g).order := by
  have hp : p ≤ Fintype.card I := by omega
  have hα : idealOrder ψ (vanishingIdeal A) = (ψ g).order := by
    rw [hA, ← pow_one (Ideal.span {g}), idealOrder_span_pow]; simp
  refine ⟨?_, ?_⟩
  · rw [liftedOrder_eq ψ t ht hp, ← idealOrder_span_pow]
    exact idealOrder_anti ψ (restricted_le_pow_span t A hg hA r)
  · rw [← hα]; exact (arc_order_sandwich ψ t ht hlen hr1 hrm A).2

/-- **Theorem 2.8, equality.** If `P ≥ r p` then `e_r = r α`. -/
theorem hypersurface_order_eq {p r : ℕ}
    (ψ : MvPolynomial (Fin p) K →+* PowerSeries K) (t : I → K) (ht : Function.Injective t)
    (hr1 : 1 ≤ r) (hP : r * p ≤ Fintype.card I)
    (A : Set (Fin p → K)) {g : MvPolynomial (Fin p) K} (hg : Irreducible g)
    (hA : vanishingIdeal A = Ideal.span {g}) :
    liftedOrder ψ t A r = (r : ℕ∞) * (ψ g).order := by
  have hp : p ≤ Fintype.card I := le_trans (Nat.le_mul_of_pos_left p hr1) hP
  obtain ⟨J, hJc, hJd⟩ := exists_disjoint_nodes (I := I) hP
  rw [liftedOrder_eq ψ t ht hp, restricted_eq_pow_span_of_disjoint t ht A hg hA hr1 J hJc hJd,
    idealOrder_span_pow]

end Nightfall.Recoverability
