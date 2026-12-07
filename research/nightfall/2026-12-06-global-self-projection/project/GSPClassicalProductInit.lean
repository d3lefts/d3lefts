import GSPControlledAccess

namespace Nightfall.GSP.Predictive
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.AffineInformation Nightfall.GSP.Fano
open scoped BigOperators
noncomputable section

variable {K I : Type} [Field K] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I]
variable {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
  [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
  [∀ i,Fintype (X i)]
variable {A : Type} (C : DualTuple K X)
variable (M : A→(i j : I)→X j→ₗ[K] X i) (off : A→Plant X)

/-- Actual independent product initialization, conditional on the
shared seed. B represents the complete tuple of all other inputs,
and O all other encoded labels and independent decoder randomness.
The local encoder only depends on its own microscopic block and seed.
The output error is taken under the original joint law. -/
theorem controlled_classical_product_initialization (D : Designated C M) (i : I)
    {R B O L : Type} [Fintype R] [Fintype B] [Fintype O] [Fintype L] [DecidableEq L]
    (seed : R→ℝ) (hs : ∀ r,0 ≤ seed r) (hs1 : ∑ r,seed r=1)
    (other : B→ℝ) (hb : ∀ b,0≤other b) (hb1 : ∑ b,other b=1)
    (context : B→Plant X)
    (otherEnc : R→B→O→ℝ)
    (ho : ∀ r b o,0≤otherEnc r b o) (ho1 : ∀ r b,∑ o,otherEnc r b o=1)
    (localEnc : R→X i→L→ℝ)
    (he : ∀ r x l,0≤localEnc r x l) (he1 : ∀ r x,∑ l,localEnc r x l=1)
    (guess : R→Fin (Module.finrank K (predictRows C M))→O→L→K)
    (ε : ℝ) (hq : 2≤Fintype.card K) (hε : ε≤1-(Fintype.card K:ℝ)⁻¹)
    (herr : ∀ j,1-(∑ r,∑ x : X i,∑ b,∑ o,∑ l,
      if D.output C M off j (Function.update (context b) i x)=guess r j o l
      then seed r*uniform (X i) x*other b*otherEnc r b o*localEnc r x l else 0) ≤ ε) :
    (Module.finrank K (localRows C M i):ℝ)*
      (Real.log (Fintype.card K)-fanoTerm (Fintype.card K) ε)≤Real.log (Fintype.card L) := by
  classical
  let w : R×B×O→ℝ := fun z=>seed z.1*other z.2.1*otherEnc z.1 z.2.1 z.2.2
  have hw : ∀ z,0≤w z := fun z=>mul_nonneg (mul_nonneg (hs _) (hb _)) (ho _ _ _)
  have hw1 : ∑ z,w z=1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    unfold w
    simp_rw [←Finset.mul_sum,ho1,mul_one,←Finset.mul_sum,hb1,mul_one,hs1]
  apply controlled_classical_local C M off D i w hw hw1
    (fun z=>context z.2.1) (fun z=>localEnc z.1)
    (fun z=>he z.1) (fun z=>he1 z.1)
    (fun z j l=>guess z.1 j z.2.2 l) ε hq hε
  intro j
  have h : (∑ z : R×B×O,w z*(1-∑ x : X i,∑ l : L,
      if D.output C M off j (Function.update (context z.2.1) i x)=guess z.1 j z.2.2 l
      then uniform (X i) x*localEnc z.1 x l else 0)) =
      1-∑ r,∑ x : X i,∑ b,∑ o,∑ l,
      if D.output C M off j (Function.update (context b) i x)=guess r j o l
      then seed r*uniform (X i) x*other b*otherEnc r b o*localEnc r x l else 0 := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hw1]
    congr 1
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have hs : (∑ b : B,∑ o : O,∑ x : X i,∑ l : L,
      w (r,b,o)*(if D.output C M off j (Function.update (context b) i x)=guess r j o l
        then uniform (X i) x*localEnc r x l else 0)) =
        ∑ x : X i,∑ b : B,∑ o : O,∑ l : L,
      w (r,b,o)*(if D.output C M off j (Function.update (context b) i x)=guess r j o l
        then uniform (X i) x*localEnc r x l else 0) := by
      have hswap : ∀ b : B,(∑ o : O,∑ x : X i,∑ l : L,
        w (r,b,o)*(if D.output C M off j (Function.update (context b) i x)=guess r j o l
          then uniform (X i) x*localEnc r x l else 0)) =
          ∑ x : X i,∑ o : O,∑ l : L,
        w (r,b,o)*(if D.output C M off j (Function.update (context b) i x)=guess r j o l
          then uniform (X i) x*localEnc r x l else 0) := fun _=>Finset.sum_comm
      simp_rw [hswap]
      exact Finset.sum_comm
    rw [hs]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro o _
    apply Finset.sum_congr rfl
    intro l _
    unfold w
    split_ifs <;> ring
  rw [h]
  exact herr j

end
end Nightfall.GSP.Predictive
