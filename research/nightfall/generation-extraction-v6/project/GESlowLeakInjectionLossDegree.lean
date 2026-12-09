import EfronSteinDegree
import GESlowLeakObservationCost

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.EfronStein Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

private theorem es_junta_zero (p : I → A → ℝ) (T S : Finset I)
    (f : (I → A) → ℝ) (hf : DependsOn T f) (h : T.card < S.card)
    (x : I → A) : esComp p S f x = 0 := by
  obtain ⟨i, hi, hiT⟩ : ∃ i ∈ S, i ∉ T := by
    by_contra hh
    push_neg at hh
    exact (not_le_of_gt h) (card_le_card hh)
  apply esComp_indep p S f x i hi
  intro z c
  apply hf
  intro j hj
  have hji : j ≠ i := by
    intro e
    subst j
    exact hiT hj
  exact Function.update_of_ne hji c z

private theorem degree_junta (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (T : Finset I) (f : (I → A) → ℝ) (hf : DependsOn T f) (d : ℕ) (hd : T.card ≤ d) :
    HasProdDegreeLE f d :=
  prodDegree_of_esDegree p hp f d fun S hS x => es_junta_zero p T S f hf (hd.trans_lt hS) x

private theorem degree_sum (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    {J : Type} [Fintype J] (c : J → ℝ) (g : J → (I → A) → ℝ) (d : ℕ)
    (hg : ∀ j, HasProdDegreeLE (g j) d) :
    HasProdDegreeLE (fun y => ∑ j, c j*g j y) d := by
  apply prodDegree_of_esDegree p hp
  intro S hS x
  rw [esComp_lin]
  exact sum_eq_zero fun j _ => by rw [esDegree_of_prodDegree p _ d (hg j) S hS x, mul_zero]

private theorem degree_mul (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (f g : (I → A) → ℝ) (d e : ℕ) (hf : HasProdDegreeLE f d) (hg : HasProdDegreeLE g e) :
    HasProdDegreeLE (fun y => f y*g y) (d+e) := by
  have hrep : (fun y => f y*g y) =
      (fun y => ∑ T : Finset I × Finset I, (1:ℝ)*(esComp p T.1 f y*esComp p T.2 g y)) := by
    funext y
    simp only [one_mul, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, es_decomp p hp]
  rw [hrep]
  apply prodDegree_of_esDegree p hp
  intro S hS x
  rw [esComp_lin]
  apply sum_eq_zero
  intro T _
  by_cases hT : T.1.card ≤ d
  · by_cases hU : T.2.card ≤ e
    · have hs : (T.1 ∪ T.2).card < S.card :=
        (card_union_le _ _).trans_lt ((Nat.add_le_add hT hU).trans_lt hS)
      rw [es_junta_zero p (T.1 ∪ T.2) S _ _ hs x, mul_zero]
      intro y z hy
      change esComp p T.1 f y * esComp p T.2 g y = esComp p T.1 f z * esComp p T.2 g z
      rw [esComp_dependsOn p T.1 f y z (fun i hi => hy i (mem_union_left T.2 hi))]
      rw [esComp_dependsOn p T.2 g y z (fun i hi => hy i (mem_union_right T.1 hi))]
    · have hz : (fun y => esComp p T.1 f y*esComp p T.2 g y) = fun _ => 0 := by
        funext y
        rw [esDegree_of_prodDegree p g e hg T.2 (Nat.lt_of_not_ge hU) y, mul_zero]
      rw [hz, es_junta_zero p ∅ S _ (by intro x y h; rfl) (by simpa using (show 0 < S.card by omega)) x, mul_zero]
  · have hz : (fun y => esComp p T.1 f y*esComp p T.2 g y) = fun _ => 0 := by
      funext y
      rw [esDegree_of_prodDegree p f d hf T.1 (Nat.lt_of_not_ge hT) y, zero_mul]
    rw [hz, es_junta_zero p ∅ S _ (by intro x y h; rfl) (by simpa using (show 0 < S.card by omega)) x, mul_zero]

private def readEvalWith (u : ℝ → ℝ) (x : I → A) : ReadTree I A → ℝ
  | .stop z => u z
  | .read i next => readEvalWith u x (next (x i))

private theorem read_with_comm (u : ℝ → ℝ) (x : I → A) (r : ReadTree I A) :
    readEvalWith u x r = u (evalRead (fun i (y : I → A) => y i) x r) := by
  induction r with
  | stop => rfl
  | read i next ih => exact ih (x i)

private theorem degree_tree_with (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (u : ℝ → ℝ) (r : ReadTree I A) (q : ℕ) (hr : Fits q r) :
    HasProdDegreeLE (fun x => readEvalWith u x r) q := by
  induction r generalizing q with
  | stop z =>
    exact degree_junta p hp ∅ _ (by intro x y h; rfl) q (by simp)
  | read i next ih =>
    cases q with
    | zero => exact False.elim hr
    | succ q =>
      change ∀ a, Fits q (next a) at hr
      have hs (a : A) : HasProdDegreeLE (fun x : I → A => if x i = a then (1:ℝ) else 0) 1 :=
        degree_junta p hp {i} _ (by
          intro x y h
          change (if x i = a then (1:ℝ) else 0) = (if y i = a then 1 else 0)
          rw [h i (mem_singleton_self i)]) 1 (by simp)
      have hsum : (fun x => readEvalWith u x (.read i next)) =
          (fun x => ∑ a : A, (1:ℝ)*((if x i = a then 1 else 0)*readEvalWith u x (next a))) := by
        funext x
        simp only [readEvalWith, one_mul, ite_mul, zero_mul]
        rw [sum_eq_single (x i)]
        · simp
        · intro a _ ha
          simp [Ne.symm ha]
        · simp
      rw [hsum]
      apply degree_sum p hp
      intro a
      have hm := degree_mul p hp _ _ 1 q (hs a) (ih a q (hr a))
      simpa only [Nat.add_comm 1 q, Nat.succ_eq_add_one] using hm

private theorem degree_mono (d e : ℕ) (h : d ≤ e) (f : (I → A) → ℝ) :
    HasProdDegreeLE f d → HasProdDegreeLE f e := by
  rintro ⟨a, h0, hf⟩
  exact ⟨a, fun T hT => h0 T (h.trans_lt hT), hf⟩

/-- Exact mixed loss degree for a paid adaptive tree on a finite alphabet.
In particular the squared tree output retains degree q, not 2q. -/
theorem paid_tree_squared_loss_prod_degree (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (f : (I → A) → ℝ) (d q : ℕ) (hf : HasProdDegreeLE f d)
    (r : ReadTree I A) (hr : Fits q r) :
    HasProdDegreeLE (fun x => (f x-evalRead (fun i y => y i) x r)^2) (max (2*d) (d+q)) := by
  let g : (I → A) → ℝ := fun x => evalRead (fun i y => y i) x r
  let D := max (2*d) (d+q)
  have hg : HasProdDegreeLE g q := by
    simpa only [g, read_with_comm, id_eq] using degree_tree_with p hp id r q hr
  have hg2 : HasProdDegreeLE (fun x => (g x)^2) q := by
    simpa only [g, read_with_comm] using degree_tree_with p hp (fun z => z^2) r q hr
  have ha : HasProdDegreeLE (fun x => f x*f x) D :=
    degree_mono _ _ (show d+d ≤ D by dsimp [D]; omega) _ (degree_mul p hp f f d d hf hf)
  have hb : HasProdDegreeLE (fun x => f x*g x) D :=
    degree_mono _ _ (le_max_right _ _) _ (degree_mul p hp f g d q hf hg)
  have hc : HasProdDegreeLE (fun x => (g x)^2) D :=
    degree_mono _ _ (show q ≤ D by dsimp [D]; omega) _ hg2
  let U : Fin 3 → (I → A) → ℝ := ![(fun x => f x*f x),(fun x => f x*g x),(fun x => (g x)^2)]
  let c : Fin 3 → ℝ := ![1,-2,1]
  have hU (j : Fin 3) : HasProdDegreeLE (U j) D := by
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  have he : (fun x => (f x-g x)^2) = fun x => ∑ j, c j*U j x := by
    funext x
    simp [c, U, Fin.sum_univ_succ]
    <;> ring
  change HasProdDegreeLE (fun x => (f x-g x)^2) D
  rw [he]
  exact degree_sum p hp c U D hU

end
end Nightfall.GEv6
