import ExactCosetAssembly
import IntegerDiagonalSearch

open scoped BigOperators Matrix
namespace Nightfall.FiniteClassification

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
  [FiniteDimensional ℚ K] [DecidableEq K]

def PairedInverse.toEquiv {α β : Type*} (p : PairedInverse α β) : α ≃ β :=
  ⟨p.val.1,p.val.2,p.property.1,p.property.2⟩

theorem unitLaurent_reindex {M N P Q : Type*} [Fintype N] [Fintype Q]
    (A : Matrix M N ℤ) (er : P ≃ M) (ec : Q ≃ N) (x : N → Kˣ) (i : P) :
    unitLaurent (Matrix.of (fun j k => A (er j) (ec k))) (x ∘ ec) i =
      unitLaurent A x (er i) := by
  unfold unitLaurent
  exact ec.prod_comp (fun k => (x k) ^ A (er i) k)

/-- Catalogue entries return literal Laurent monomial parametrizations,
    with no existential solver in the membership predicate of each piece. -/
structure LaurentPiece (K : Type*) [Field K] (n : ℕ) where
  dimension : ℕ
  phase : Fin n → K
  exponent : Fin n → Fin dimension → ℤ
  deriving DecidableEq

def LaurentPiece.points {n : ℕ} (p : LaurentPiece K n) : Set (Fin n → K) :=
  Set.range (Nightfall.PoweredClosure.param p.phase p.exponent)

def diagonalCatalogue {m n : ℕ} (b : Fin m → Kˣ) (q : ℕ)
    (roots : ℕ → Finset Kˣ) : DiagonalData m n → Finset (LaurentPiece K n)
  | ⟨r,k,_,er,ec,d,U,_,V,_⟩ =>
    let T := roots (q * ∏ i : Fin r, d i)
    (checkedCosetLabels T d (unitLaurent U (b ∘ er.val.1))).image fun v =>
      { dimension := k
        phase := fun j => ∏ i : Fin r, (((v i : Kˣ) ^ V (ec.val.2 j) (.inl i) : Kˣ) : K)
        exponent := fun j l => V (ec.val.2 j) (.inr l) }

def producedCatalogue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → Kˣ) (q : ℕ) (roots : ℕ → Finset Kˣ) : Finset (LaurentPiece K n) :=
  diagonalCatalogue b q roots (produceDiagonal A).val

theorem diagonalCatalogue_exact {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → Kˣ) (q : ℕ) (hq : 0 < q) (hb : ∀ i, (b i)^q = 1)
    (roots : ℕ → Finset Kˣ)
    (hroots : ∀ Q, 0 < Q → ∀ u : Kˣ, u ^ Q = 1 → u ∈ roots Q)
    (c : DiagonalData m n) (hc : validDiagonal A c) (x : Fin n → Kˣ) :
    unitLaurent A x = b ↔
      ∃ p ∈ diagonalCatalogue b q roots c, (fun i => (x i : K)) ∈ p.points := by
  rcases c with ⟨r,k,z,er,ec,d,U,Ui,V,Vi⟩
  let er' := er.toEquiv
  let ec' := ec.toEquiv
  let A' := Matrix.of (fun i j => A (er' i) (ec' j))
  let b' : Fin r ⊕ Fin z → Kˣ := b ∘ er'
  let x' : Fin r ⊕ Fin k → Kˣ := x ∘ ec'
  let Q := q * ∏ i, d i
  let T := roots Q
  obtain ⟨hd,hU,hV,hD⟩ := hc
  have hcert : checkDiagonalCert A' (rectangularDiagonal d) U Ui V Vi = true :=
    decide_eq_true ⟨hU,hV,by
      change U * Matrix.of (fun i j => A (er.val.1 i) (ec.val.1 j)) * V = _
      rw [hD]
      ext (i|i) (j|j) <;> rfl⟩
  have hQ : 0 < Q := Nat.mul_pos hq (Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (hd i).ne')))
  have hb' (i : Fin r) : (unitLaurent U b' (.inl i))^q = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact unitLaurent_preserves_common_order U b' q (fun i =>
      congrArg (fun u : Kˣ => (u : K)) (hb (er' i))) (.inl i)
  have he : unitLaurent A x = b ↔ unitLaurent A' x' = b' := by
    constructor
    · intro h
      funext i
      rw [unitLaurent_reindex A er' ec' x i, h]
      rfl
    · intro h
      funext i
      obtain ⟨j,rfl⟩ := er'.surjective i
      exact (unitLaurent_reindex A er' ec' x j).symm.trans (congrFun h j)
  rw [he, checkedCosetLabels_exact A' b' U Ui V Vi d hcert T q hb' (hroots Q hQ)]
  have hparam (v : Fin r → T) (y : Fin k → Kˣ) (j : Fin n) :
      ((decodedCoset V (fun i => (v i : Kˣ)) y (ec'.symm j) : Kˣ) : K) =
      Nightfall.PoweredClosure.param
        (fun j => ∏ i : Fin r, (((v i : Kˣ) ^ V (ec.val.2 j) (.inl i) : Kˣ) : K))
        (fun j l => V (ec.val.2 j) (.inr l)) y j :=
    congrFun (decodedCoset_as_param V (fun i => (v i : Kˣ)) y) (ec'.symm j)
  constructor
  · rintro ⟨v,hv,y,hy⟩
    refine ⟨_,Finset.mem_image.mpr ⟨v,hv,rfl⟩,y,?_⟩
    funext j
    rw [← hparam, hy]
    exact congrArg (fun i => (x i : K)) (ec'.apply_symm_apply j)
  · rintro ⟨p,hp,y,hy⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    refine ⟨v,hv,y,?_⟩
    funext i
    apply Units.ext
    have h := congrFun hy (ec' i)
    change Nightfall.PoweredClosure.param _ _ y (ec' i) = (x (ec' i) : K) at h
    rw [← hparam, Equiv.symm_apply_apply] at h
    exact h

set_option maxHeartbeats 1200000 in
theorem producedCatalogue_exact {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → Kˣ) (q : ℕ) (hq : 0 < q) (hb : ∀ i, (b i)^q = 1)
    (roots : ℕ → Finset Kˣ)
    (hroots : ∀ Q, 0 < Q → ∀ u : Kˣ, u ^ Q = 1 → u ∈ roots Q)
    (x : Fin n → Kˣ) :
    unitLaurent A x = b ↔
      ∃ p ∈ producedCatalogue A b q roots, (fun i => (x i : K)) ∈ p.points :=
  diagonalCatalogue_exact A b q hq hb roots hroots _ (produceDiagonal A).property x

#print axioms producedCatalogue_exact
end Nightfall.FiniteClassification
