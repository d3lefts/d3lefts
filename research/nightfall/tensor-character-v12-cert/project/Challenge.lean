import Models

namespace Nightfall.TensorCharacterV12
open Finset
set_option maxHeartbeats 5000000
theorem frequency_delete {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (S C : Finset I) (hCS : C ⊆ S)
    (hz : (∑ i ∈ C, f i) = 0) (hc : 3 ≤ C.card) :
    (∑ i ∈ S \ C, f i) = (∑ i ∈ S, f i) ∧ (S \ C).card + 3 ≤ S.card := by sorry

theorem primitive_subsupport {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (S : Finset I) :
    ∃ T : Finset I, T ⊆ S ∧ Primitive f T ∧ (∑ i ∈ T, f i) = (∑ i ∈ S, f i) := by sorry

theorem selector_disjoint {I : Type*} [DecidableEq I]
    (S C U : Finset I) (hd : Disjoint U C) :
    U ⊆ S \ C ↔ U ⊆ S := by sorry

theorem color_disjoint {I K : Type*} [DecidableEq I]
    (color : I → K) (U V : Finset I) (i j : K) (hij : i ≠ j)
    (hu : ∀ a ∈ U, color a = i) (hv : ∀ a ∈ V, color a = j) :
    Disjoint U V := by sorry

theorem exponent_closed (k r : ℕ) (hr : r < 3) :
    2 * depthExp (3*k+r) + k = 3*k*k + 2*r*k := by sorry

theorem exponent_table :
    smallQueryExp 2 = 1 ∧ smallQueryExp 4 = 7 ∧
    generalQueryExp 6 = 20 ∧ generalQueryExp 8 = 32 := by sorry

theorem norm_recurrence_step (L a c B W : ℝ) (p e : ℕ)
    (hL : 1 ≤ L) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hB0 : 0 ≤ B) (hB : B ≤ a * L^p) (hW : W ≤ c * L^e) :
    1+B+B*W ≤ (1+a+a*c)*L^(p+e) := by sorry

theorem stochastic_row_split {X : Type*} [Fintype X] [Nonempty X]
    (v : X → ℝ) (a : ℝ) (ha : 0 < a) (hz : ∑ x, v x = 0)
    (hn : ∑ x, |v x| ≤ a) :
    ∃ p n : X → ℝ, (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ n x) ∧
      (∑ x, p x = 1) ∧ (∑ x, n x = 1) ∧
      (∀ x, v x = (a/2)*(p x-n x)) := by sorry

theorem threshold_card {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (t H : ℝ)
    (hH : (∑ a, rootInfluence A g a) ≤ H) :
    ((selected A g t).card : ℝ)*t ≤ H := by sorry

theorem threshold_energy {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (t H : ℝ)
    (ht : 0 ≤ t) (hH : (∑ a, rootInfluence A g a) ≤ H) :
    (∑ S ∈ omitted A g t, (g S)^2) ≤ t*H := by sorry

theorem fiber_energy {A G : Type*} [Fintype G] [DecidableEq G]
    (S : Finset A) (z : A → G) (b : A → ℝ) (K : ℕ)
    (hK : ∀ v, (S.filter (fun a => z a = v)).card ≤ K) :
    (∑ v : G, (fiber S z b v)^2) ≤ (K : ℝ) * ∑ a ∈ S, (b a)^2 := by sorry

theorem threshold_fiber_budget {I G : Type*}
    [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (z : Finset I → G)
    (K : ℕ) (H r : ℝ) (hK0 : 0 < K) (hH0 : 0 < H) (hr : 0 < r)
    (hH : (∑ a, rootInfluence A g a) ≤ H)
    (hK : ∀ v, (A.filter (fun S => z S = v)).card ≤ K) :
    ∃ J : Finset I, (J.card : ℝ) ≤ (K : ℝ)*H^2/r ∧
      (∑ v : G, (fiber (A.filter (fun S => ¬ S ⊆ J)) z g v)^2) ≤ r := by sorry

end Nightfall.TensorCharacterV12
