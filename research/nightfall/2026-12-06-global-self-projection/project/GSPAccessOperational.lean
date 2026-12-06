import GSPActualAccess

namespace Nightfall.GSP.Fano
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation

variable {A M : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype M] [DecidableEq M]
variable {r : ℕ}

/-- The previously certified conditional error is exactly the error event
in the actual joint source/message law. No positive-cell premise. -/
theorem access_error_event (p : (Fin r → A) × M → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x,p x=1)
    (guess : Fin r → M → A) (i : Fin r) :
    accessError p guess i =
      1 - ∑ z, if z.1 i=guess i z.2 then p z else 0 := by
  classical
  let f : (Fin r → A) × M → ℝ :=
    fun z => if z.1 i=guess i z.2 then 1 else 0
  have hrow (m : M) :
      accessCoordinate p i m (guess i m) =
        ∑ z, conditionalMass Prod.snd p m z * f z := by
    unfold accessCoordinate accessPosterior
    rw [slice_composition]
    unfold sliceMass
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z.2=m
    · by_cases he : z.1 i=guess i m <;>
        simp [f,Function.comp_apply,hz,he]
    · simp [conditionalMass,f,hz]
  have hw : ∑ m,accessMessage p m=1 :=
    (slice_mass_total Prod.snd p).trans hp1
  unfold accessError
  simp_rw [mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,hw]
  congr 1
  simp_rw [hrow]
  unfold accessMessage
  rw [conditional_expectation_sum Prod.snd p f hp]
  apply Finset.sum_congr rfl
  intro z _
  by_cases he : z.1 i=guess i z.2 <;> simp [f,he]

/-- Actual randomized encoder kernel on a finite input, followed by a
surjective uniform-label map, with independently distributed side information. -/
theorem actual_kernel_access {X S : Type}
    [Fintype X] [Nonempty X] [Fintype S]
    (weight : S → ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (read : X → (Fin r → A))
    (hread : sliceMass read (uniform X)=uniform (Fin r → A))
    (encode : S → X → M → ℝ)
    (he : ∀ s x m,0≤encode s x m) (he1 : ∀ s x,∑ m,encode s x m=1)
    (guess : S → Fin r → M → A) (ε : ℝ)
    (hq : 2≤Fintype.card A) (hε : ε≤1-(Fintype.card A:ℝ)⁻¹)
    (herr : ∀ i,
      (∑ s,weight s*(1-∑ x : X,∑ m : M,
        if read x i=guess s i m then uniform X x*encode s x m else 0))≤ε) :
    (r:ℝ)*(Real.log (Fintype.card A)-fanoTerm (Fintype.card A) ε)≤
      Real.log (Fintype.card M) := by
  classical
  let z : X × M → (Fin r → A) × M := fun v => (read v.1,v.2)
  let P : S → X × M → ℝ := fun s v => uniform X v.1*encode s v.1 v.2
  let Q := fun s => sliceMass z (P s)
  have hP0 : ∀ s v,0≤P s v := fun s v =>
    mul_nonneg (uniform_nonnegative X v.1) (he s v.1 v.2)
  have hP1 : ∀ s,∑ v,P s v=1 := by
    intro s
    rw [Fintype.sum_prod_type]
    simp only [P,←Finset.mul_sum,he1,mul_one]
    exact uniform_total X
  have hQ0 : ∀ s v,0≤Q s v := fun s => slice_nonneg z (P s) (hP0 s)
  have hQ1 : ∀ s,∑ v,Q s v=1 := fun s =>
    (slice_mass_total z (P s)).trans (hP1 s)
  have hU : ∀ s,sliceMass Prod.fst (Q s)=uniform (Fin r → A) := by
    intro s
    rw [←hread]
    unfold Q
    rw [slice_composition]
    funext u
    unfold sliceMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : read x=u
    · simp [z,P,Function.comp_apply,hx,←Finset.mul_sum,he1]
    · simp [z,Function.comp_apply,hx]
  have hE (s : S) (i : Fin r) :
      accessError (Q s) (guess s) i =
        1-∑ x : X,∑ m : M,
          if read x i=guess s i m then uniform X x*encode s x m else 0 := by
    rw [access_error_event (Q s) (hQ0 s) (hQ1 s)]
    congr 1
    let c : ((Fin r → A) × M) → Bool :=
      fun v => decide (v.1 i=guess s i v.2)
    have hc := congrFun (slice_composition z c (P s)) true
    unfold Q
    change sliceMass c (sliceMass z (P s)) true = _ at hc
    unfold sliceMass at hc
    simp only [c,Function.comp_apply,decide_eq_true_eq] at hc
    change (∑ v : (Fin r → A) × M, if v.1 i=guess s i v.2 then sliceMass z (P s) v else 0) =
      ∑ v : X × M, if read v.1 i=guess s i v.2 then P s v else 0 at hc
    rw [Fintype.sum_prod_type (f := fun v : X × M => if read v.1 i=guess s i v.2 then P s v else 0)] at hc
    change _ = _
    
    exact hc
  apply actual_access_common_error weight hw hw1 Q hQ0 hQ1 hU guess ε hq hε
  intro i
  simp_rw [hE]
  exact herr i

end Nightfall.GSP.Fano
