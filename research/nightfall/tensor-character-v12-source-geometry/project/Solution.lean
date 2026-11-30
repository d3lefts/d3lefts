import Geometry
import Connectivity

namespace Nightfall.TensorCharacterV12.SourceGeometry
open Finset
open Nightfall.TensorCharacterV12.Wave4
set_option maxHeartbeats 10000000
theorem binary_one_coordinate {K : Type*} (a : K → F2) (ha : a ≠ 0) :
    ∃ k, a k = 1 := by
  by_contra h
  push_neg at h
  apply ha
  funext k
  generalize he : a k = z
  fin_cases z
  · rfl
  · exact False.elim (h k he)

theorem nonzero_tensor_product {P K : Type*} (a : P → F2) (b : K → F2)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (fun z : P × K => a z.1 * b z.2) ≠ 0 := by
  obtain ⟨x,hx⟩ := binary_one_coordinate a ha
  obtain ⟨y,hy⟩ := binary_one_coordinate b hb
  intro h
  have he := congrFun h (x,y)
  simpa [hx,hy] using he

theorem binary_product_one (a b : F2) (h : a*b=1) : a=1 ∧ b=1 := by
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at h
    exact zero_ne_one h
  have hb : b ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h
    exact zero_ne_one h
  constructor
  · fin_cases a
    · exact False.elim (ha rfl)
    · rfl
  · fin_cases b
    · exact False.elim (hb rfl)
    · rfl

theorem tensor_factors_unique {P K : Type*} (a c : P → F2) (b d : K → F2)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (he : ∀ x y, a x*b y = c x*d y) :
    a = c ∧ b = d := by
  obtain ⟨x,hx⟩ := binary_one_coordinate a ha
  obtain ⟨y,hy⟩ := binary_one_coordinate b hb
  have hprod : c x*d y = 1 := by simpa [hx,hy] using (he x y).symm
  obtain ⟨hcx,hdy⟩ := binary_product_one _ _ hprod
  constructor
  · funext z
    simpa [hy,hdy] using he z y
  · funext z
    simpa [hx,hcx] using he x z

theorem prefix_tensor_nonzero {I K : Type*} (f : I → ℕ → K → F2)
    (hb : ∀ i j, f i j ≠ 0) (i : I) (L : ℕ) :
    prefixTensor f L i ≠ 0 := by
  induction L with
  | zero =>
    intro h
    have he := congrFun h PUnit.unit
    exact one_ne_zero he
  | succ n ih =>
    exact nonzero_tensor_product (prefixTensor f n i) (f i n) ih (hb i n)

theorem prefix_tensor_unique {I K : Type*} (f : I → ℕ → K → F2)
    (hb : ∀ i j, f i j ≠ 0) (i j : I) (L : ℕ) :
    prefixTensor f L i = prefixTensor f L j ↔ ∀ k < L, f i k = f j k := by
  induction L with
  | zero =>
    constructor
    · intro _ k hk
      omega
    · intro _
      rfl
  | succ n ih =>
    constructor
    · intro h
      have he : ∀ x : Coord K n, ∀ y : K,
          prefixTensor f n i x * f i n y =
          prefixTensor f n j x * f j n y := by
        intro x y
        exact congrFun h (x,y)
      obtain ⟨hpre,hlast⟩ := tensor_factors_unique
        (prefixTensor f n i) (prefixTensor f n j) (f i n) (f j n)
        (prefix_tensor_nonzero f hb i n) (hb i n) he
      intro k hk
      by_cases heq : k = n
      · simpa [heq] using hlast
      · exact ih.mp hpre k (by omega)
    · intro h
      have hpre := ih.mpr (fun k hk => h k (by omega))
      have hlast := h n (by omega)
      change tens (prefixTensor f n) (fun r => f r n) i =
        tens (prefixTensor f n) (fun r => f r n) j
      funext z
      change prefixTensor f n i z.1 * f i n z.2 =
        prefixTensor f n j z.1 * f j n z.2
      rw [hpre,hlast]

theorem minimal_relation_connected {I P : Type*} [Fintype I] [DecidableEq I]
    (p : I → P → F2) (hz : (∑ i, p i) = 0)
    (hm : ∀ A : Finset I, A.Nonempty → A ≠ univ → (∑ i ∈ A,p i) ≠ 0) :
    Connected p := by
  intro A hne hpr hs
  apply hm A hne hpr
  funext x
  have hzero (y : P) : ∑ i : I, (1:F2)*p i y = 0 := by
    simpa only [one_mul,Finset.sum_apply,Pi.zero_apply] using congrFun hz y
  simpa only [one_mul,Finset.sum_apply,Pi.zero_apply] using hs (fun _ => 1) hzero x

theorem rank_connected_locality {I K : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ) (hb : ∀ i j, f i j ≠ 0)
    (hc : 1 < Fintype.card I)
    (hcon : ∀ A : Finset I, A.Nonempty → A ≠ univ →
      rowRank (prefixTensor f L) ≠ Module.finrank F2 (rowSpan (prefixTensor f L) A) +
      Module.finrank F2 (rowSpan (prefixTensor f L) Aᶜ)) :
    ((range L).filter (Varying f)).card + 1 ≤ rowRank (prefixTensor f L) ∧
      ((range L).filter (Varying f)).card + 2 ≤ Fintype.card I := by
  have h := (connected_iff_rank_connected (prefixTensor f L)).mpr hcon
  have hloc := connected_locality f L hb h
  have hr := connected_rank_strict (prefixTensor f L) h hc
  exact ⟨hloc,by omega⟩

theorem minimal_circuit_locality {I K : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ) (hb : ∀ i j, f i j ≠ 0)
    (hc : 1 < Fintype.card I) (hz : (∑ i, prefixTensor f L i) = 0)
    (hm : ∀ A : Finset I, A.Nonempty → A ≠ univ →
      (∑ i ∈ A,prefixTensor f L i) ≠ 0) :
    ((range L).filter (Varying f)).card + 2 ≤ Fintype.card I := by
  have h := minimal_relation_connected (prefixTensor f L) hz hm
  have hloc := connected_locality f L hb h
  have hr := connected_rank_strict (prefixTensor f L) h hc
  omega

end Nightfall.TensorCharacterV12.SourceGeometry
