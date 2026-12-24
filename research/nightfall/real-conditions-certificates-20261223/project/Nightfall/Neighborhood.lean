import Nightfall.AlgebraicLift
import Mathlib.Data.Fintype.Powerset

namespace Nightfall.Recoverability

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- A finite family of edit masks of size at most s. -/
abbrev Mask (I : Type*) [DecidableEq I] (s : ℕ) :=
  {S : Finset I // S.card ≤ s}

def cappedNeighborhood {p : ℕ} (t : I → K) (A : Set (Fin p → K)) (s : ℕ) :
    Set (I → K) :=
  {z | ∃ S : Mask I s, z ∈ EditCylinder (evaluateCode t) A (S.val : Set I)}

theorem cappedNeighborhood_mono {p s u : ℕ} (t : I → K)
    (A : Set (Fin p → K)) (h : s ≤ u) :
    cappedNeighborhood t A s ⊆ cappedNeighborhood t A u := by
  rintro z ⟨S,hS⟩
  exact ⟨⟨S.val,S.property.trans h⟩,hS⟩

theorem cappedNeighborhood_codeword {p m s : ℕ} (t : I → K)
    (ht : Function.Injective t) (hlen : Fintype.card I = p+m-1)
    (hm : 0 < m) (hs : s < m) (A : Set (Fin p → K)) (a : Fin p → K) :
    evaluateCode t a ∈ cappedNeighborhood t A s ↔ a ∈ A := by
  constructor
  · rintro ⟨S,hS⟩
    exact (codeword_neighborhood_iff t ht hlen hm s hs A a).mp
      ⟨S.val,S.property,hS⟩
  · intro h
    exact ⟨⟨∅,by simp⟩,a,h,fun _ _ => rfl⟩

theorem cappedNeighborhood_disjoint {p m s u : ℕ} (t : I → K)
    (ht : Function.Injective t) (hlen : Fintype.card I = p+m-1)
    (hm : 0 < m) (hbudget : s+u < m)
    (A B : Set (Fin p → K)) (hab : Disjoint A B) :
    Disjoint (cappedNeighborhood t A s) (cappedNeighborhood t B u) := by
  rw [Set.disjoint_left]
  rintro z ⟨S,hS⟩ ⟨T,hT⟩
  have h := separated_cylinders t ht hlen hm S.val T.val
    (lt_of_le_of_lt (Nat.add_le_add S.property T.property) hbudget) A B hab
  exact Set.disjoint_left.mp h hS hT

/-- A nonempty proper base has a nonempty proper coded neighborhood,
    with explicit codeword witnesses on both sides. -/
theorem cappedNeighborhood_nontrivial {p m s : ℕ} (t : I → K)
    (ht : Function.Injective t) (hlen : Fintype.card I = p+m-1)
    (hm : 0 < m) (hs : s < m) (A : Set (Fin p → K))
    (a b : Fin p → K) (ha : a ∈ A) (hb : b ∉ A) :
    (cappedNeighborhood t A s).Nonempty ∧ cappedNeighborhood t A s ≠ Set.univ := by
  refine ⟨⟨evaluateCode t a,(cappedNeighborhood_codeword t ht hlen hm hs A a).mpr ha⟩,?_⟩
  intro he
  apply hb
  apply (cappedNeighborhood_codeword t ht hlen hm hs A b).mp
  rw [he]
  exact Set.mem_univ _

/-- A canonical interpolation subset may be fixed for each edit mask. -/
theorem exists_retained_subset {p m s : ℕ} (hlen : Fintype.card I = p+m-1)
    (hm : 0 < m) (hs : s < m) (S : Mask I s) :
    ∃ J : Finset I, J.card = p ∧ ∀ i ∈ J, i ∉ S.val := by
  classical
  have hc : p ≤ (Finset.univ \ S.val).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hlen]
    have := S.property
    omega
  obtain ⟨J,hJ,hcard⟩ := Finset.exists_subset_card_eq hc
  exact ⟨J,hcard,fun i hi => (Finset.mem_sdiff.mp (hJ hi)).2⟩

/-- The algebraic neighborhood of a nonlinear zero set is represented by
    one polynomial over the real field. Every cylinder retains its
    actual witness, not merely the closure of a projection. -/
theorem cappedNeighborhood_polynomial {p m s : ℕ} {A : Type*} [Fintype A]
    (t : I → ℝ) (ht : Function.Injective t)
    (hlen : Fintype.card I = p+m-1) (hm : 0 < m) (hs : s < m)
    (g : A → MvPolynomial (Fin p) ℝ) :
    ∃ f : MvPolynomial I ℝ, ∀ z,
      z ∈ cappedNeighborhood t (zeroSet g) s ↔ MvPolynomial.eval z f = 0 := by
  classical
  choose J hJ hret using (exists_retained_subset (I:=I) hlen hm hs)
  let F : Mask I s → A ⊕ I → MvPolynomial I ℝ :=
    fun S => cylinderPolynomial g S.val (J S) t
  refine ⟨∏ S : Mask I s, ∑ a : A ⊕ I, (F S a)^2,?_⟩
  intro z
  rw [polynomial_union_certificate F z]
  apply exists_congr
  intro S
  exact cylinder_polynomial_iff g S.val (J S) t ht (hJ S) (hret S) z

end Nightfall.Recoverability

namespace Nightfall.Recoverability

variable {K L I : Type*} [Field K] [Field L] [Fintype I] [DecidableEq I]

theorem zeroSet_map_trace {A B : Type*} (e : K →+* L)
    (g : A → MvPolynomial B K) (a : B → K) :
    e ∘ a ∈ zeroSet (fun i => MvPolynomial.map e (g i)) ↔ a ∈ zeroSet g := by
  change (∀ i, MvPolynomial.eval (e ∘ a) (MvPolynomial.map e (g i)) = 0) ↔
    ∀ i, MvPolynomial.eval a (g i) = 0
  simp only [← MvPolynomial.map_eval, map_eq_zero_iff e e.injective]

theorem cappedNeighborhood_trace {p m s : ℕ} (e : K →+* L)
    (t : I → K) (ht : Function.Injective t) (hlen : Fintype.card I = p+m-1)
    (hm : 0 < m) (hs : s < m) (A : Set (Fin p → K)) (B : Set (Fin p → L))
    (htrace : ∀ a, e ∘ a ∈ B ↔ a ∈ A) (z : I → K) :
    e ∘ z ∈ cappedNeighborhood (e ∘ t) B s ↔
      z ∈ cappedNeighborhood t A s := by
  classical
  apply exists_congr
  intro S
  obtain ⟨J,hJ,hret⟩ := exists_retained_subset (I:=I) hlen hm hs S
  exact exact_field_trace e t ht S.val J hJ hret A B htrace z

/-- Both chains of the nonlinear transfer have finite polynomial
    descriptions, exact number-field trace, and pointwise separation.
    This endpoint supplies the geometry independently of physical decoding. -/
theorem two_chain_geometry {p m : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    (t : I → K) (e : K →+* ℝ) (ht : Function.Injective t)
    (hlen : Fintype.card I = p+m-1) (hm : 0 < m)
    (g : A → MvPolynomial (Fin p) K) (h : B → MvPolynomial (Fin p) K)
    (hab : Disjoint (zeroSet (fun i => MvPolynomial.map e (g i)))
      (zeroSet (fun i => MvPolynomial.map e (h i)))) :
    ∀ r : Fin m, ∃ F G : MvPolynomial I ℝ,
      (∀ z, MvPolynomial.eval z F = 0 ↔
        z ∈ cappedNeighborhood (e ∘ t) (zeroSet (fun i => MvPolynomial.map e (g i))) r.val) ∧
      (∀ z, MvPolynomial.eval z G = 0 ↔
        z ∈ cappedNeighborhood (e ∘ t) (zeroSet (fun i => MvPolynomial.map e (h i))) (m-1-r.val)) ∧
      (∀ z, ¬ (MvPolynomial.eval z F = 0 ∧ MvPolynomial.eval z G = 0)) ∧
      (∀ z : I → K, MvPolynomial.eval (e ∘ z) F = 0 ↔
        z ∈ cappedNeighborhood t (zeroSet g) r.val) ∧
      (∀ z : I → K, MvPolynomial.eval (e ∘ z) G = 0 ↔
        z ∈ cappedNeighborhood t (zeroSet h) (m-1-r.val)) := by
  classical
  intro r
  have hr : r.val < m := r.isLt
  have hr' : m-1-r.val < m := by omega
  obtain ⟨F,hF⟩ := cappedNeighborhood_polynomial (e ∘ t) (e.injective.comp ht)
    hlen hm hr (fun i => MvPolynomial.map e (g i))
  obtain ⟨G,hG⟩ := cappedNeighborhood_polynomial (e ∘ t) (e.injective.comp ht)
    hlen hm hr' (fun i => MvPolynomial.map e (h i))
  refine ⟨F,G,fun z => (hF z).symm,fun z => (hG z).symm,?_,?_,?_⟩
  · intro z he
    have hd := cappedNeighborhood_disjoint (e ∘ t) (e.injective.comp ht)
      hlen hm (s:=r.val) (u:=m-1-r.val) (by omega) _ _ hab
    exact Set.disjoint_left.mp hd ((hF z).mpr he.1) ((hG z).mpr he.2)
  · intro z
    exact (hF (e ∘ z)).symm.trans
      (cappedNeighborhood_trace e t ht hlen hm hr _ _ (zeroSet_map_trace e g) z)
  · intro z
    exact (hG (e ∘ z)).symm.trans
      (cappedNeighborhood_trace e t ht hlen hm hr' _ _ (zeroSet_map_trace e h) z)

end Nightfall.Recoverability
