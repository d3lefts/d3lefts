import GEUniformTensorReadouts
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Exact zero Wyner cost for the order-zero, one, and two shadows of the
all-depth tensor-character source. Pair tests use distinct original sites. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.Route1Polylog
open Nightfall.ProductSpace.Mixture

theorem finite_generator_cost_nonnegative {X : Type} [Fintype X]
    {A : (X → ℝ) → Prop} {p : X → ℝ} (G : Generator A p) : 0 ≤ G.cost := by
  apply sub_nonneg.mpr
  change (∑ t, G.w t * entropy (G.Q t)) ≤ entropy (mixture G.w G.Q)
  unfold entropy mixture
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := G.w) (p := fun t => G.Q t x)
    (fun t _ => G.w_nonneg t) G.w_total (fun t _ => G.Q_nonneg t x)

section Product
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]

theorem scalar_wyner_nonnegative (p : (I → A) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) : 0 ≤ wynerCI p := by
  obtain ⟨G,hG⟩ := wyner_generator_exists p hp h1
  rw [wyner_minimum_cost p G hG]
  exact finite_generator_cost_nonnegative G

theorem scalar_wyner_zero_of_product (p : (I → A) → ℝ) (hp : ProductAllowed p) :
    wynerCI p = 0 := by
  have pp := product_allowed_prob p hp
  let w : Fin 1 → ℝ := fun _ => 1
  let Q : Fin 1 → (I → A) → ℝ := fun _ => p
  have hm : mixture w Q = p := by
    funext x
    simp [mixture,w,Q,Fin.sum_univ_one]
  obtain ⟨G,hG⟩ := finite_generator_of_mixture ProductAllowed p w Q
    (fun _ => zero_le_one) (by simp [w, Fin.sum_univ_one])
    (fun _ => pp.1) (fun _ => pp.2) (fun _ => hp) hm
  have H : G.cost = 0 := by
    rw [hG]
    unfold generatorInfo
    rw [hm]
    simp [w,Q,Fin.sum_univ_one]
  rw [← H]
  exact wyner_minimum_cost p G (fun F => H ▸ finite_generator_cost_nonnegative F)

end Product

namespace TensorAxis

private abbrev Word (L : ℕ) := Sites L → ZMod 2

def shortMarginalsMatch (L k : ℕ) (p q : Word L → ℝ) : Prop :=
  (1 ≤ k → ∀ i : Sites L, finiteEntropyPush (fun w : Word L => w i) p =
    finiteEntropyPush (fun w : Word L => w i) q) ∧
  (2 ≤ k → ∀ i j : Sites L, i ≠ j →
    finiteEntropyPush (fun w : Word L => (w i,w j)) p =
      finiteEntropyPush (fun w : Word L => (w i,w j)) q)

private theorem push_short_compose {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    (f : A → B) (g : B → C) (p : A → ℝ) :
    finiteEntropyPush g (finiteEntropyPush f p) = finiteEntropyPush (g ∘ f) p := by
  classical
  funext z
  let φ : B → ℝ := fun y => if g y = z then 1 else 0
  calc
    _ = ∑ y, finiteEntropyPush f p y * φ y := by
      unfold finiteEntropyPush
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : g y = z <;> simp [φ,h]
    _ = ∑ x, p x * φ (f x) := finite_entropy_push_expectation f p φ
    _ = _ := by
      unfold finiteEntropyPush
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : g (f x) = z <;> simp [φ,h]

theorem uniform_ambient_is_product (L : ℕ) : ProductAllowed (uniformFiniteLaw (Word L)) := by
  refine ⟨fun _ => uniformFiniteLaw (ZMod 2),fun _ _ => by unfold uniformFiniteLaw; positivity,
    fun _ => uniform_finite_law_total (ZMod 2),?_⟩
  funext w
  change 1 / (Fintype.card (Word L) : ℝ) =
    ∏ _i : Sites L, (1 / (Fintype.card (ZMod 2) : ℝ))
  rw [Fintype.card_fun, Finset.prod_const, Finset.card_univ, Nat.cast_pow, one_div_pow]

theorem uniform_product_matches_short_tensor_marginals (L k : ℕ) :
    shortMarginalsMatch L k (uniformFiniteLaw (Word L))
      (finiteEntropyPush (evaluate L) (uniformFiniteLaw (BasisSites L → ZMod 2))) := by
  classical
  constructor
  · intro _ i
    rw [push_short_compose]
    change finiteEntropyPush (fun w : Word L => w i) (uniformFiniteLaw (Word L)) =
      finiteEntropyPush (fun s => evaluate L s i) (uniformFiniteLaw (BasisSites L → ZMod 2))
    rw [uniform_single_readout]
    let f : Word L →+ ZMod 2 :=
      {toFun := fun w => w i, map_zero' := rfl, map_add' := fun _ _ => rfl}
    exact uniform_finite_law_push_surjective f (fun v => ⟨fun _ => v,rfl⟩)
  · intro _ i j hij
    rw [push_short_compose]
    change finiteEntropyPush (fun w : Word L => (w i,w j)) (uniformFiniteLaw (Word L)) =
      finiteEntropyPush (fun s => (evaluate L s i,evaluate L s j))
        (uniformFiniteLaw (BasisSites L → ZMod 2))
    rw [uniform_pair_readout L i j hij]
    let f : Word L →+ (ZMod 2 × ZMod 2) :=
      {toFun := fun w => (w i,w j), map_zero' := rfl, map_add' := fun _ _ => rfl}
    apply uniform_finite_law_push_surjective f
    rintro ⟨a,b⟩
    refine ⟨fun t => if t = i then a else b,?_⟩
    simp [f,hij.symm]

/-- A nonnegative probability law that matches at the requested short
locality has nonnegative Wyner cost, and the ambient fair product law
attains exactly zero. -/
theorem tensor_short_shadow_wyner_zero (L k : ℕ) (hk : k ≤ 2) :
    IsLeast {v : ℝ | ∃ p : Word L → ℝ,
      (∀ w, 0 ≤ p w) ∧ (∑ w, p w = 1) ∧
        shortMarginalsMatch L k p
          (finiteEntropyPush (evaluate L) (uniformFiniteLaw (BasisSites L → ZMod 2))) ∧
        wynerCI p = v} 0 := by
  have ha := uniform_ambient_is_product L
  have hp := product_allowed_prob _ ha
  refine ⟨⟨_,hp.1,hp.2,uniform_product_matches_short_tensor_marginals L k,
    scalar_wyner_zero_of_product _ ha⟩,?_⟩
  rintro v ⟨p,hp0,hp1,_,rfl⟩
  exact scalar_wyner_nonnegative p hp0 hp1

end TensorAxis
end Nightfall.GEv6
