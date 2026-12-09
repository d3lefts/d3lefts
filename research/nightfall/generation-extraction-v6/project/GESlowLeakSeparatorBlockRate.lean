import GESlowLeakSeparatorProductSchedule
import GESlowLeakBlockProductRule
import GESlowLeakSeparatorRule

namespace Nightfall.GEv6
open Finset Classical Nightfall.GEv6.Regroup Nightfall.GEv6.Het
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Influence
noncomputable section
variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A] [Nonempty A]

private def readAllD {K X : Type} : (n : ℕ) → (Fin n → K) →
    ((Fin n → X) → ℝ) → DTree K X
  | 0, _, v => .leaf (v (fun i => Fin.elim0 i)) false
  | n+1, j, v => .node (j 0) fun a =>
      readAllD n (fun i => j i.succ) (fun z => v (Fin.cases a z))

private theorem read_all_D_queries {K X : Type} (n : ℕ) (j : Fin n → K)
    (v : (Fin n → X) → ℝ) (x : K → X) : (readAllD n j v).queries x ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (readAllD n (fun i => j i.succ) (fun z => v (Fin.cases (x (j 0)) z))).queries x + 1 ≤ n+1
    exact Nat.add_le_add_right (ih _ _) 1

private theorem read_all_D_eval {K X : Type} (n : ℕ) (j : Fin n → K)
    (v : (Fin n → X) → ℝ) (x : K → X) : (readAllD n j v).eval x = v (fun i => x (j i)) := by
  induction n with
  | zero =>
    change v (fun i => Fin.elim0 i) = v _
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    change (readAllD n (fun i => j i.succ)
      (fun z => v (Fin.cases (x (j 0)) z))).eval x = v _
    rw [ih]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem product_schedule_or_full {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (p : J → X → ℝ) (hp0 : ∀ j a,0≤p j a) (hp1 : ∀ j,∑ a,p j a=1)
    (f : (J → X) → ℝ) (B η : ℝ) (hB : 0<B) (hη : 0<η)
    (hf : ∀ x,|f x|≤B) (hd : HasProdDegreeLE f 2) :
    ∃ t : DTree J X, (∀ x,t.queries x ≤ min (Fintype.card J)
      ⌈(4*((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2)*B^2)/η⌉₊) ∧
      (∑ x,prodMass p x*(f x-t.eval x)^2)≤η := by
  let q := ⌈(4*((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2)*B^2)/η⌉₊
  change ∃ t : DTree J X, (∀ x,t.queries x ≤ min (Fintype.card J) q) ∧
    (∑ x,prodMass p x*(f x-t.eval x)^2)≤η
  by_cases h : Fintype.card J≤q
  · let E := Fintype.equivFin J
    let v := fun z : Fin (Fintype.card J) → X => f (fun j => z (E j))
    let t := readAllD (Fintype.card J) E.symm v
    refine ⟨t,fun x => (read_all_D_queries _ _ _ x).trans (by rw [min_eq_left h]),?_⟩
    have he (x : J → X) : t.eval x=f x := by
      rw [show t=readAllD _ E.symm v from rfl,read_all_D_eval]
      simp [v]
    simpa [he] using hη.le
  · obtain ⟨t,ht,hT⟩ := separator_quadratic_product_schedule p hp0 hp1 f B η hB hη hf hd
    exact ⟨t,fun x => (ht x).trans (by rw [min_eq_right (Nat.le_of_not_ge h)]),hT⟩

/-- Decode actual block reads into original coordinates, including the
all-block fallback that yields the exact minimum in the printed budget. -/
theorem separator_residual_block_rate (blk : I → J) (p : (I → A) → ℝ)
    (hprod : ProductAllowedH (blockLaw blk p))
    (b : ℕ) (hb : ∀ j,(univ.filter (fun i => blk i=j)).card≤b)
    (f : (I → A) → ℝ) (B η : ℝ) (hB : 0<B) (hη : 0<η)
    (hf : ∀ x,|f x|≤B) (hd : HasProdDegreeLE f 2) :
    ∃ t : DTree I A, (∀ x,t.queries x≤b*min (Fintype.card J)
      ⌈(4*((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2)*B^2)/η⌉₊) ∧
      (∑ x,p x*(f x-t.eval x)^2)≤η := by
  obtain ⟨P,hP0,hP1,hP⟩ := hprod
  let Q := fun j => pushMass (tagB blk j) (P j)
  have hQ0 : ∀ j a,0≤Q j a := fun j a => pushMass_nonneg _ (hP0 j) a
  have hQ1 : ∀ j,∑ a,Q j a=1 := fun j => (pushMass_total _ _).trans (hP1 j)
  let F : (J → I → A) → ℝ := fun z => f (fun i => z (blk i) i)
  obtain ⟨t,ht,hr⟩ := product_schedule_or_full Q hQ0 hQ1 F B η hB hη
    (fun z => hf _) (deg_block_regroup blk hd)
  have hF (x : I → A) : F (tagMap (tagB blk) (restrictB blk x)) = f x := by
    simp [F,tagMap,tagB,restrictB]
  let t' := compileBlocks blk t
  refine ⟨t',fun x => (compileBlocks_queries blk b hb t x).trans
    (Nat.mul_le_mul_left b (ht _)),?_⟩
  have hmass : pushMass (tagMap (tagB blk)) (blockLaw blk p)=prodMass Q := by
    rw [hP,pushMass_prodH]
    rfl
  have he : ∑ x,p x*(f x-t'.eval x)^2 =
      ∑ z,pushMass (tagMap (tagB blk)) (blockLaw blk p) z*(F z-t.eval z)^2 := by
    rw [sum_pushMass_mul]
    refine Fintype.sum_equiv (blockEquiv blk) _ _ (fun x => ?_)
    simp only [blockEquiv_apply,t',compileBlocks_eval,hF]
    rfl
  rw [he,hmass]
  exact hr

end
end Nightfall.GEv6
