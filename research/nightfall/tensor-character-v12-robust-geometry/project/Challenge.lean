import Models
namespace Nightfall.TensorCharacterV12.RobustGeometry
open Finset
set_option maxHeartbeats 10000000
theorem hd_triangle {I : Type*} [Fintype I] [DecidableEq I]
    (x y z : I → Bool) : hd x z ≤ hd x y + hd y z := by sorry

theorem hd_symm {I : Type*} [Fintype I] [DecidableEq I]
    (x y : I → Bool) : hd x y = hd y x := by sorry

theorem local_encoder_distance {I K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (E : (K → A) → (I → Bool)) (L : I → Finset K)
    (hlocal : ∀ i z z', (∀ j ∈ L i, z j = z' j) → E z i = E z' i)
    (j : K) (z z' : K → A) (hz : ∀ k, k ≠ j → z k = z' k) :
    hd (E z) (E z') ≤ (incidence L j).card := by sorry

theorem robust_light_pair {I K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (C : Set (I → Bool)) (D t : ℕ)
    (E : (K → A) → (I → Bool)) (R : (I → Bool) → (K → A)) (L : I → Finset K)
    (hlocal : ∀ i z z', (∀ j ∈ L i, z j = z' j) → E z i = E z' i)
    (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hd x y)
    (j : K) (hj : 2*t+(incidence L j).card < D)
    (z z' : K → A) (x x' : I → Bool)
    (hx : x ∈ C) (hx' : x' ∈ C)
    (hr : R x = z) (hr' : R x' = z')
    (he : hd (E z) x ≤ t) (he' : hd (E z') x' ≤ t)
    (hz : ∀ k, k ≠ j → z k = z' k) : z = z' := by sorry

theorem heavy_incidence_bound {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (L : I → Finset K) (b s : ℕ) (hL : ∀ i, (L i).card ≤ b) :
    s * (univ.filter fun j => s ≤ (incidence L j).card).card ≤ b * Fintype.card I := by sorry

theorem rectangle_mem {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (R : K → Finset A) (x : K → A) : x ∈ rectangle R ↔ ∀ i, x i ∈ R i := by sorry

theorem rectangle_double_bound {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (R : K → Finset A) (U : Finset (K → A)) (hU : U ⊆ rectangle R)
    (hiso : Isolated U) (i : K) (a b : A) (ha : a ∈ R i) (hb : b ∈ R i)
    (hab : a ≠ b) : 2*U.card ≤ (rectangle R).card := by sorry

theorem rectangle_mode_bound {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (R : K → Finset A) (U : Finset (K → A)) (m : K → A)
    (hm : ∀ i, m i ∈ R i) (hU : U ⊆ rectangle R) (hiso : Isolated U) :
    (U.erase m).card ≤ (rectangle R \ U).card := by sorry
end Nightfall.TensorCharacterV12.RobustGeometry
