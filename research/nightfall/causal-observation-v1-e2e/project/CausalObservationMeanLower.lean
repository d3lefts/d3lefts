import CausalObservationComposition

/-! Proposition 7.1: the actual fair-bit independent-mean witness.
The proof works for arbitrary real leaf estimates on trees that never
repeat a paid coordinate; it charges expected depth and hence also any
uniform worst-case depth bound. -/
namespace Nightfall.CausalObservation
open Finset
open Nightfall.Route1Polylog
open Nightfall.PaperVI
open Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence
open Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.Mixture

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def fairBits (_ : ι) (_ : Bool) : ℝ := 1/2

theorem fairBits_total (i : ι) : ∑ b : Bool, fairBits i b = 1 := by
  norm_num [fairBits,Fintype.sum_bool]

noncomputable def bitVal (b : Bool) : ℝ := if b then 1 else 0

noncomputable def partialMean (S : Finset ι) (c K : ℝ) (x : ι → Bool) : ℝ :=
  (c + ∑ i ∈ S, bitVal (x i))/K

theorem partialMean_section (S : Finset ι) (c K : ℝ) (j : ι) (hj : j ∈ S) (b : Bool) :
    sect (partialMean S c K) j b = partialMean (S.erase j) (c+bitVal b) K := by
  funext x
  unfold sect partialMean
  congr 1
  rw [← Finset.add_sum_erase _ _ hj]
  simp only [Function.update_self]
  have he : (∑ i ∈ S.erase j, bitVal (Function.update x j b i)) =
      ∑ i ∈ S.erase j, bitVal (x i) :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [he]
  ring

theorem partialMean_inv (S : Finset ι) (c K : ℝ) (j : ι) (hj : j ∉ S) :
    Inv (partialMean S c K) j := by
  intro x b
  unfold partialMean
  congr 1
  apply congrArg (fun z : ℝ => c+z)
  exact Finset.sum_congr rfl fun i hi => by
    rw [Function.update_of_ne (fun he => hj (he ▸ hi))]

theorem partialMean_degree (S : Finset ι) (c K : ℝ) :
    HasProdDegreeLE (partialMean S c K) 1 := by
  classical
  let F : ι → (ι → Bool) → ℝ := fun i x => if i ∈ S then bitVal (x i) else 0
  have hd : HasProdDegreeLE (fun x => ∑ i, F i x) 1 := by
    apply deg_of_terms F (fun i => {i}) 1
    · intro i; left; simp
    · intro i x y hxy
      dsimp [F]
      rw [hxy i (by simp)]
  have h := deg_smul (1/K) (deg_add (deg_const c 1) hd)
  convert h using 1
  funext x
  unfold partialMean F
  rw [Finset.sum_filter]
  ring

theorem partialMean_influence (S : Finset ι) (c K : ℝ) (hK : 0 < K) (j : ι) :
    pinfl fairBits (partialMean S c K) j =
      if j ∈ S then 1/(4*K^2) else 0 := by
  classical
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    have hdiff (x : ι → Bool) (b : Bool) :
        partialMean S c K x-partialMean S c K (Function.update x j b) =
          (bitVal (x j)-bitVal b)/K := by
      unfold partialMean
      rw [← Finset.add_sum_erase _ _ hj,← Finset.add_sum_erase _ _ hj]
      simp only [Function.update_self]
      have he : (∑ i ∈ S.erase j, bitVal (Function.update x j b i)) =
          ∑ i ∈ S.erase j, bitVal (x i) :=
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [he]
      ring
    unfold pinfl
    simp_rw [hdiff]
    have he (x : ι → Bool) :
        (∑ b : Bool, prodMass fairBits x*fairBits j b*
          (((bitVal (x j)-bitVal b)/K)^2/2)) = prodMass fairBits x*(1/(4*K^2)) := by
      cases hx : x j <;>
        simp [Fintype.sum_bool,bitVal,fairBits,hx] <;>
        field_simp [hK.ne'] <;> ring
    rw [Finset.sum_congr rfl (fun x _ => he x),← Finset.sum_mul,
      sum_prodMass fairBits fairBits_total,one_mul]
  · rw [if_neg hj]
    unfold pinfl
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ => by
      rw [partialMean_inv S c K j hj x b,sub_self]
      ring

theorem partialMean_variance (S : Finset ι) (c K : ℝ) (hK : 0 < K) :
    pvar fairBits (partialMean S c K) = (S.card : ℝ)/(4*K^2) := by
  have hp0 : ∀ i : ι, ∀ b : Bool, 0 ≤ fairBits i b := by intros; norm_num [fairBits]
  have h1 := efron_stein_actual fairBits hp0 fairBits_total (partialMean S c K)
  have h2 := Itot_le_degree_var fairBits hp0 fairBits_total (partialMean S c K) 1
    (partialMean_degree S c K)
  unfold Itot at h2
  norm_num at h2
  have he : (∑ j, pinfl fairBits (partialMean S c K) j) = (S.card : ℝ)/(4*K^2) := by
    simp_rw [partialMean_influence S c K hK]
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul,div_eq_mul_inv]
  rw [he] at h1 h2
  exact le_antisymm h1 h2

/-- Shape invariant: all nodes are distinct unread coordinates on each
path, without imposing anything on a leaf's estimator. -/
def ReadOnly : Finset ι → DTree ι Bool → Prop
  | _, .leaf _ _ => True
  | S, .node j ts => j ∈ S ∧ ∀ b, ReadOnly (S.erase j) (ts b)

theorem readOnly_inv (S : Finset ι) (t : DTree ι Bool) (ht : ReadOnly S t)
    (j : ι) (hj : j ∉ S) (x : ι → Bool) (b : Bool) :
    t.eval (Function.update x j b) = t.eval x ∧
      t.queries (Function.update x j b) = t.queries x := by
  induction t generalizing S with
  | leaf a flag => exact ⟨rfl,rfl⟩
  | node k ts ih =>
      obtain ⟨hk,hnext⟩ := ht
      have hne : k ≠ j := fun he => hj (he ▸ hk)
      have hj' : j ∉ S.erase k := fun h => hj (Finset.mem_of_mem_erase h)
      have h := ih (x k) _ (hnext (x k)) hj'
      simp only [DTree.eval,DTree.queries,Function.update_of_ne hne]
      rw [h.1,h.2]
      exact ⟨rfl,rfl⟩

/-- Exact expected-read lower bound for any fresh adaptive tree and any
leaf estimator. Conditional means are not assumed. -/
theorem partialMean_tree_lower (S : Finset ι) (c K : ℝ) (hK : 0 < K)
    (t : DTree ι Bool) (ht : ReadOnly S t) :
    (S.card : ℝ)-pexp fairBits (fun x => (t.queries x : ℝ)) ≤
      (4*K^2)*pexp fairBits (fun x => (partialMean S c K x-t.eval x)^2) := by
  classical
  induction t generalizing S c with
  | leaf a bad =>
      have h := pvar_le_shift fairBits fairBits_total (partialMean S c K) a
      rw [partialMean_variance S c K hK] at h
      have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*K^2 by positivity)
      have he : (4*K^2)*((S.card : ℝ)/(4*K^2)) = S.card := by field_simp [hK.ne']
      rw [he] at hh
      simpa [DTree.queries,DTree.eval,pexp] using hh
  | node j ts ih =>
      obtain ⟨hj,hnext⟩ := ht
      have hi (b : Bool) := ih b (S.erase j) (c+bitVal b) (hnext b)
      let G : Bool → (ι → Bool) → ℝ := fun b x =>
        (partialMean (S.erase j) (c+bitVal b) K x-(ts b).eval x)^2
      let C : Bool → (ι → Bool) → ℝ := fun b x => ((ts b).queries x : ℝ)
      have hinvG : ∀ b x a, G b (Function.update x j a) = G b x := by
        intro b x a
        have hn : j ∉ S.erase j := Finset.notMem_erase j S
        dsimp [G]
        rw [partialMean_inv _ _ _ j hn x a,(readOnly_inv _ _ (hnext b) j hn x a).1]
      have hinvC : ∀ b x a, C b (Function.update x j a) = C b x := by
        intro b x a
        dsimp [C]
        rw [(readOnly_inv _ _ (hnext b) j (Finset.notMem_erase j S) x a).2]
      have hG : pexp fairBits (fun x => (partialMean S c K x-(DTree.node j ts).eval x)^2) =
          ∑ b, fairBits j b*pexp fairBits (G b) := by
        unfold pexp
        have he (x : ι → Bool) : (partialMean S c K x-(DTree.node j ts).eval x)^2 = G (x j) x := by
          dsimp [G,DTree.eval]
          have h := congrFun (partialMean_section S c K j hj (x j)) x
          rw [sect_self] at h
          rw [h]
        simp_rw [he]
        exact sum_split fairBits fairBits_total j G hinvG
      have hC : pexp fairBits (fun x => ((DTree.node j ts).queries x : ℝ)) =
          1+∑ b, fairBits j b*pexp fairBits (C b) := by
        unfold pexp
        simp only [DTree.queries,Nat.cast_add,Nat.cast_one,mul_add,Finset.sum_add_distrib,mul_one,
          sum_prodMass fairBits fairBits_total]
        rw [sum_split fairBits fairBits_total j C hinvC]
        ring
      have hsum : (∑ b, fairBits j b*((S.erase j).card-pexp fairBits (C b))) ≤
          ∑ b, fairBits j b*((4*K^2)*pexp fairBits (G b)) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hi b) (by norm_num [fairBits])
      have hcard : ((S.erase j).card : ℝ) = S.card-1 := by
        rw [Finset.card_erase_of_mem hj,Nat.cast_sub (Finset.card_pos.mpr ⟨j,hj⟩)]
        norm_num
      simp only [hcard,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,fairBits_total,one_mul] at hsum
      have hright : (∑ b, fairBits j b*(4*K^2*pexp fairBits (G b))) =
          4*K^2*(∑ b, fairBits j b*pexp fairBits (G b)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [hright] at hsum
      rw [hC,hG]
      linarith only [hsum]

theorem independent_mean_lower (k : ℕ) (hk : k = Fintype.card ι) (hk0 : 0 < k)
    (m : ℕ) (t : DTree ι Bool) (ht : ReadOnly univ t)
    (hm : ∀ x, t.queries x ≤ m) :
    ((k:ℝ)-m)/(4*(k:ℝ)^2) ≤
      pexp fairBits (fun x => (partialMean univ 0 k x-t.eval x)^2) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk0
  have h := partialMean_tree_lower (univ : Finset ι) 0 k hkR t ht
  have hE : pexp fairBits (fun x => (t.queries x : ℝ)) ≤ m := by
    unfold pexp
    calc
      _ ≤ ∑ x : ι → Bool, prodMass fairBits x*(m:ℝ) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hm x)
          (prodMass_nonneg' fairBits (by intros; norm_num [fairBits]) x)
      _ = _ := by rw [← Finset.sum_mul,sum_prodMass fairBits fairBits_total,one_mul]
  rw [div_le_iff₀ (show 0 < 4*(k:ℝ)^2 by positivity)]
  rw [Finset.card_univ,← hk] at h
  nlinarith only [h,hE]

#print axioms Nightfall.CausalObservation.partialMean_variance
#print axioms Nightfall.CausalObservation.partialMean_tree_lower
#print axioms Nightfall.CausalObservation.independent_mean_lower
end Nightfall.CausalObservation
