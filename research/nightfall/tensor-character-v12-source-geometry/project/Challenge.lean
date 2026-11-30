import Geometry
import Connectivity

namespace Nightfall.TensorCharacterV12.SourceGeometry
open Finset
open Nightfall.TensorCharacterV12.Wave4
set_option maxHeartbeats 10000000
theorem binary_one_coordinate {K : Type*} (a : K → F2) (ha : a ≠ 0) :
    ∃ k, a k = 1 := by sorry

theorem nonzero_tensor_product {P K : Type*} (a : P → F2) (b : K → F2)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (fun z : P × K => a z.1 * b z.2) ≠ 0 := by sorry

theorem binary_product_one (a b : F2) (h : a*b=1) : a=1 ∧ b=1 := by sorry

theorem tensor_factors_unique {P K : Type*} (a c : P → F2) (b d : K → F2)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (he : ∀ x y, a x*b y = c x*d y) :
    a = c ∧ b = d := by sorry

theorem prefix_tensor_nonzero {I K : Type*} (f : I → ℕ → K → F2)
    (hb : ∀ i j, f i j ≠ 0) (i : I) (L : ℕ) :
    prefixTensor f L i ≠ 0 := by sorry

theorem prefix_tensor_unique {I K : Type*} (f : I → ℕ → K → F2)
    (hb : ∀ i j, f i j ≠ 0) (i j : I) (L : ℕ) :
    prefixTensor f L i = prefixTensor f L j ↔ ∀ k < L, f i k = f j k := by sorry

theorem minimal_relation_connected {I P : Type*} [Fintype I] [DecidableEq I]
    (p : I → P → F2) (hz : (∑ i, p i) = 0)
    (hm : ∀ A : Finset I, A.Nonempty → A ≠ univ → (∑ i ∈ A,p i) ≠ 0) :
    Connected p := by sorry

theorem rank_connected_locality {I K : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ) (hb : ∀ i j, f i j ≠ 0)
    (hc : 1 < Fintype.card I)
    (hcon : ∀ A : Finset I, A.Nonempty → A ≠ univ →
      rowRank (prefixTensor f L) ≠ Module.finrank F2 (rowSpan (prefixTensor f L) A) +
      Module.finrank F2 (rowSpan (prefixTensor f L) Aᶜ)) :
    ((range L).filter (Varying f)).card + 1 ≤ rowRank (prefixTensor f L) ∧
      ((range L).filter (Varying f)).card + 2 ≤ Fintype.card I := by sorry

theorem minimal_circuit_locality {I K : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ) (hb : ∀ i j, f i j ≠ 0)
    (hc : 1 < Fintype.card I) (hz : (∑ i, prefixTensor f L i) = 0)
    (hm : ∀ A : Finset I, A.Nonempty → A ≠ univ →
      (∑ i ∈ A,prefixTensor f L i) ≠ 0) :
    ((range L).filter (Varying f)).card + 2 ≤ Fintype.card I := by sorry

end Nightfall.TensorCharacterV12.SourceGeometry
