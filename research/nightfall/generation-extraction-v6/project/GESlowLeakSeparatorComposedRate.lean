import GESlowLeakSeparatorBlockRate
import EfronSteinDegree

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.EfronStein Nightfall.GEv6.Regroup Nightfall.GEv6.Het
noncomputable section
variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A] [Nonempty A]

/-- Fixing an actual separator assignment preserves the original
interaction-degree upper bound on the remaining coordinates. -/
theorem product_degree_fix_separator (s : ℕ) (z : Fin s → A)
    (f : (Fin s ⊕ I → A) → ℝ) (d : ℕ) (hf : HasProdDegreeLE f d) :
    HasProdDegreeLE (fun x : I → A => f (Sum.elim z x)) d := by
  classical
  let a₀ : A := Classical.choice inferInstance
  let p : I → A → ℝ := fun _ a => if a=a₀ then 1 else 0
  have hp : ∀ i,∑ a,p i a=1 := by intro i; simp [p]
  apply prodDegree_of_esDegree p hp
  intro S hS x
  obtain ⟨c,hc,he⟩ := hf
  let F := fun k : Finset (Fin s ⊕ I) × (Fin s ⊕ I → A) =>
    fun y : I → A => indMono k.1 k.2 (Sum.elim z y)
  let b := fun k : Finset (Fin s ⊕ I) × (Fin s ⊕ I → A) => c k.1 k.2
  have hF : (fun y : I → A => f (Sum.elim z y)) = fun y => ∑ k,b k*F k y := by
    funext y
    rw [Fintype.sum_prod_type]
    exact he _
  rw [hF, esComp_lin]
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : d < k.1.card
  · simp [b,hc _ hk _]
  let U := (univ : Finset I).filter (fun i => Sum.inr i ∈ k.1)
  have hU : U.card ≤ k.1.card := by
    have hsub : U.image (Sum.inr : I → Fin s ⊕ I) ⊆ k.1 := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hj).2
    have hcard := Finset.card_image_of_injective U
      (Sum.inr_injective : Function.Injective (Sum.inr : I → Fin s ⊕ I))
    rw [← hcard]
    exact card_le_card hsub
  have hdep : DependsOn U (F k) := by
    intro y y' h
    unfold F indMono
    apply prod_congr rfl
    intro i hi
    cases i with
    | inl j => rfl
    | inr j =>
      change (if y j=k.2 (Sum.inr j) then (1:ℝ) else 0) =
        (if y' j=k.2 (Sum.inr j) then 1 else 0)
      rw [h j (mem_filter.mpr ⟨mem_univ _,hi⟩)]
  obtain ⟨i,hi,hiU⟩ : ∃ i ∈ S, i ∉ U := by
    by_contra! h
    have hcard : S.card ≤ U.card := card_le_card h
    omega
  have hz := esComp_indep p S (F k) x i hi (fun y a => hdep _ _ (by
    intro j hj
    have hji : j ≠ i := by intro e; subst j; exact hiU hj
    exact Function.update_of_ne hji a y))
  rw [hz,mul_zero]

private def residualPaid (s : ℕ) : ℕ → DTree I A → ReadTree (Fin s ⊕ I) A
  | _, .leaf v _ => .stop v
  | 0, .node _ _ => .stop 0
  | q+1, .node j ts => .read (Sum.inr j) fun a => residualPaid s q (ts a)

private theorem residual_paid_fits (s q : ℕ) (t : DTree I A) :
    Fits q (residualPaid s q t) := by
  induction q generalizing t with
  | zero => cases t <;> trivial
  | succ q ih =>
    cases t with
    | leaf => trivial
    | node j ts => exact fun a => ih (ts a)

private theorem residual_paid_eval (s : ℕ) (t : DTree I A) (x : Fin s ⊕ I → A) :
    ∀ q, t.queries (fun i => x (Sum.inr i)) ≤ q →
      evalRead (fun i (y : Fin s ⊕ I → A) => y i) x (residualPaid s q t) =
        t.eval (fun i => x (Sum.inr i)) := by
  induction t with
  | leaf => intro q _; cases q <;> rfl
  | node j ts ih =>
    intro q hq
    cases q with
    | zero =>
      change (ts (x (Sum.inr j))).queries (fun i => x (Sum.inr i)) +1 ≤ 0 at hq
      omega
    | succ q =>
      change (ts (x (Sum.inr j))).queries (fun i => x (Sum.inr i)) +1 ≤ q+1 at hq
      exact ih (x (Sum.inr j)) q (by omega)

private def splitAtSeparator (s : ℕ) :
    (Fin s ⊕ I → A) ≃ (Fin s → A) × (I → A) where
  toFun x := (fun j => x (Sum.inl j),fun i => x (Sum.inr i))
  invFun z := Sum.elim z.1 z.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv z := by cases z; rfl

/-- L10 on labeled original coordinates: charge the full observed
separator once, condition the supplied law, then charge only reads of
residual blocks. The supporting factorization uses the actual source
mass, not free access to its latent state. -/
theorem paid_separator_quadratic_observation
    (s : ℕ) (p : (Fin s ⊕ I → A) → ℝ)
    (w : (Fin s → A) → ℝ) (q : (Fin s → A) → (I → A) → ℝ)
    (hw0 : ∀ z,0≤w z) (hw1 : ∑ z,w z=1)
    (hfac : ∀ z y, p (Sum.elim z y) = w z*q z y)
    (blk : I → J) (b : ℕ) (hb : ∀ j,(univ.filter (fun i => blk i=j)).card≤b)
    (hprod : ∀ z, 0<w z → ProductAllowedH (blockLaw blk (q z)))
    (f : (Fin s ⊕ I → A) → ℝ) (B η : ℝ) (hB : 0<B) (hη : 0<η)
    (hf : ∀ x,|f x|≤B) (hd : HasProdDegreeLE f 2) :
    ∃ t : ReadTree (Fin s ⊕ I) A,
      Fits (s+b*min (Fintype.card J)
        ⌈(4*((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2)*B^2)/η⌉₊) t ∧
      treeLoss (fun i x => x i) f p t≤η := by
  classical
  let k := b*min (Fintype.card J) ⌈(4*((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2)*B^2)/η⌉₊
  let F := fun z y => f (Sum.elim z y)
  have hh (z : Fin s → A) : ∃ t : DTree I A, (∀ y,t.queries y ≤ k) ∧
      w z*(∑ y,q z y*(F z y-t.eval y)^2) ≤ w z*η := by
    by_cases hz : 0<w z
    · obtain ⟨t,ht,hT⟩ := separator_residual_block_rate blk (q z) (hprod z hz)
        b hb (F z) B η hB hη (fun y => hf _) (product_degree_fix_separator s z f 2 hd)
      exact ⟨t,ht,mul_le_mul_of_nonneg_left hT (hw0 z)⟩
    · have hz' : w z=0 := le_antisymm (le_of_not_gt hz) (hw0 z)
      exact ⟨.leaf 0 false,fun _ => Nat.zero_le _,by simp [hz']⟩
  choose t ht hT using hh
  let after := fun z => residualPaid s k (t z)
  let r := readSeparator s Sum.inl after
  refine ⟨r,read_separator_fits s Sum.inl after k (fun z => residual_paid_fits s k (t z)),?_⟩
  rw [treeLoss_eq_original_mse]
  have he (x : Fin s ⊕ I → A) :
      evalRead (fun i (y : Fin s ⊕ I → A) => y i) x r =
        (t (fun j => x (Sum.inl j))).eval (fun i => x (Sum.inr i)) := by
    rw [show r=readSeparator s Sum.inl after from rfl,read_separator_eval]
    exact residual_paid_eval s _ x k (ht _ _)
  calc
    _ = ∑ z : (Fin s → A) × (I → A), w z.1*(q z.1 z.2*(F z.1 z.2-(t z.1).eval z.2)^2) := by
      refine Fintype.sum_equiv (splitAtSeparator (I:=I) (A:=A) s) _ _ (fun x => ?_)
      let z := fun j => x (Sum.inl j)
      let y := fun i => x (Sum.inr i)
      have hx : Sum.elim z y=x := (splitAtSeparator (I:=I) (A:=A) s).left_inv x
      have hp : p x=w z*q z y := by rw [← hfac z y,hx]
      rw [he]
      change p x*(f x-(t z).eval y)^2 = w z*(q z y*(f (Sum.elim z y)-(t z).eval y)^2)
      rw [hp,hx]
      ring
    _ = ∑ z,w z*(∑ y,q z y*(F z y-(t z).eval y)^2) := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro z _
      change (∑ y,w z*(q z y*(F z y-(t z).eval y)^2)) = _
      rw [Finset.mul_sum]
    _ ≤ ∑ z,w z*η := sum_le_sum fun z _ => hT z
    _ = η := by rw [← Finset.sum_mul,hw1,one_mul]

end
end Nightfall.GEv6
