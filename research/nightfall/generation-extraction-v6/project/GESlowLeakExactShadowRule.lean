import GESlowLeakObservationCost
import LocalMomentRisk

namespace Nightfall.GEv6
open Finset Nightfall.LocalMomentRisk Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-- The actual read tree, not an abstract leaf expansion, can be multiplied
by a local factor without exceeding its support size plus paid depth. -/
theorem local_moment_read_tree (p q : (I → A) → ℝ) (K : ℕ)
    (hm : LocalMomentAgreement p q K) (r : ReadTree I A) (φ : ℝ → ℝ) :
    ∀ (n : ℕ) (S : Finset I) (g : (I → A) → ℝ),
      Fits n r → S.card+n ≤ K → DependsOn S g →
      expectation p (fun x => g x*φ (evalRead (fun i x => x i) x r)) =
        expectation q (fun x => g x*φ (evalRead (fun i x => x i) x r)) := by
  intro n
  induction n generalizing r with
  | zero =>
    intro S g hr hs hg
    cases r with
    | read i next => exact False.elim hr
    | stop a =>
      apply hm S (by omega)
      intro x y hxy
      change g x*φ a = g y*φ a
      rw [hg x y hxy]
  | succ n ih =>
    intro S g hr hs hg
    cases r with
    | stop a =>
      apply hm S (by omega)
      intro x y hxy
      change g x*φ a = g y*φ a
      rw [hg x y hxy]
    | read i next =>
      let G := fun a (x : I → A) => g x*(if x i=a then (1:ℝ) else 0)
      have hsplit (x : I → A) :
          g x*φ (evalRead (fun i x => x i) x (.read i next)) =
            ∑ a,G a x * φ (evalRead (fun i x => x i) x (next a)) := by
        rw [Finset.sum_eq_single (x i)]
        · simp [G,evalRead]
        · intro a _ ha
          simp [G,Ne.symm ha]
        · simp
      simp_rw [hsplit]
      rw [expectation_sum,expectation_sum]
      apply Finset.sum_congr rfl
      intro a _
      have hi : DependsOn ({i} : Finset I) (fun x : I → A =>
          if x i=a then (1:ℝ) else 0) := by
        intro x y he
        change (if x i=a then (1:ℝ) else 0) = (if y i=a then 1 else 0)
        rw [he i (by simp)]
      have hcard : (S ∪ {i}).card ≤ S.card+1 :=
        (card_union_le _ _).trans (by simp)
      exact ih (next a) (S ∪ {i}) (G a) (hr a) (by omega) (dependsOn_mul hg hi)

/-- Moment agreement transfers the loss of the actual paid tree, including
signed reference weights and repeated reads. -/
theorem exact_shadow_tree_mse (p q : (I → A) → ℝ) (d n : ℕ)
    (hm : LocalMomentAgreement p q (max (2*d) (d+n)))
    (f : (I → A) → ℝ) (hd : HasProdDegreeLE f d)
    (r : ReadTree I A) (hr : Fits n r) :
    (∑ x,p x*(f x-evalRead (fun i y => y i) x r)^2) =
      ∑ x,q x*(f x-evalRead (fun i y => y i) x r)^2 := by
  classical
  let t := fun x : I → A => evalRead (fun i x => x i) x r
  change expectation p (fun x => (f x-t x)^2) = expectation q (fun x => (f x-t x)^2)
  rcases hd with ⟨a,ha,hf⟩
  let g := fun k : Finset I × (I → A) => fun x => a k.1 k.2 * indMono k.1 k.2 x
  let U := (univ : Finset (Finset I × (I → A)))
  have hf' (x : I → A) : f x = ∑ k ∈ U,g k x := by
    rw [Fintype.sum_prod_type]
    exact hf x
  have hdep (k : Finset I × (I → A)) : DependsOn k.1 (g k) := by
    apply dependsOn_const_mul _ _
    intro x y hxy
    unfold indMono
    exact Finset.prod_congr rfl fun i hi => by rw [hxy i hi]
  have hzero (k : Finset I × (I → A)) (hk : d < k.1.card) (x : I → A) : g k x = 0 := by
    simp [g,ha _ hk _]
  have hft : expectation p (fun x => f x*t x) = expectation q (fun x => f x*t x) := by
    simp_rw [hf',Finset.sum_mul]
    rw [expectation_sum,expectation_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.1.card ≤ d
    · exact local_moment_read_tree p q _ hm r id n k.1 (g k) hr
        ((Nat.add_le_add_right hk n).trans (le_max_right _ _)) (hdep k)
    · simp [hzero k (lt_of_not_ge hk),expectation]
  have hff : expectation p (fun x => (f x)^2) = expectation q (fun x => (f x)^2) := by
    simp_rw [hf',pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [expectation_sum,expectation_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [expectation_sum,expectation_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hk : k.1.card ≤ d
    · by_cases hl : l.1.card ≤ d
      · apply hm (k.1 ∪ l.1) ((card_union_le _ _).trans
          ((Nat.add_le_add hk hl).trans (by omega))) _ (dependsOn_mul (hdep k) (hdep l))
      · simp [hzero l (lt_of_not_ge hl),expectation]
    · simp [hzero k (lt_of_not_ge hk),expectation]
  have htt : expectation p (fun x => (t x)^2) = expectation q (fun x => (t x)^2) := by
    simpa using (local_moment_read_tree p q _ hm r (fun y => y^2) n ∅
      (fun _ => 1) hr (by simp) (fun _ _ _ => rfl))
  rw [expectation_sub_sq, hff,hft,htt,← expectation_sub_sq]

theorem exact_shadow_observation_rule (p q : (I → A) → ℝ) (d n : ℕ) (τ : ℝ)
    (hm : LocalMomentAgreement p q (max (2*d) (d+n)))
    (hq : ObservationCostAt q d τ n) :
    ObservationCostAt p d τ n := by
  intro f hb hd
  obtain ⟨r,hr,herr⟩ := hq f hb hd
  refine ⟨r,hr,?_⟩
  rw [treeLoss_eq_original_mse,exact_shadow_tree_mse p q d n hm f hd r hr]
  simpa only [treeLoss_eq_original_mse] using herr

end
end Nightfall.GEv6
