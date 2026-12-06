import GSPEntropyConverse

namespace Nightfall.GSP.Fano
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation

variable {A M : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype M] [DecidableEq M]
variable {r : ℕ}

noncomputable def accessMessage (p : (Fin r → A) × M → ℝ) : M → ℝ :=
  sliceMass Prod.snd p

noncomputable def accessPosterior (p : (Fin r → A) × M → ℝ) (m : M) :
    (Fin r → A) → ℝ :=
  sliceMass Prod.fst (conditionalMass Prod.snd p m)

noncomputable def accessCoordinate (p : (Fin r → A) × M → ℝ) (i : Fin r) (m : M) :
    A → ℝ := sliceMass (fun x : Fin r → A => x i) (accessPosterior p m)

noncomputable def accessError (p : (Fin r → A) × M → ℝ)
    (guess : Fin r → M → A) (i : Fin r) : ℝ :=
  ∑ m,accessMessage p m*(1-accessCoordinate p i m (guess i m))

theorem access_error_mem (p : (Fin r → A) × M → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) (guess : Fin r → M → A) (i : Fin r) :
    accessError p guess i ∈ Set.Icc (0:ℝ) 1 := by
  classical
  let w := accessMessage p
  let Q := accessCoordinate p i
  have hw0 : ∀ m,0≤w m := slice_nonneg Prod.snd p hp
  have hw1 : ∑ m,w m=1 := (slice_mass_total Prod.snd p).trans hp1
  have hQ0 (m : M) (a : A) : 0≤Q m a :=
    slice_nonneg _ _ (slice_nonneg _ _ (conditional_nonneg Prod.snd p hp m)) a
  have hQ1 (m : M) (hm : w m≠0) : ∑ a,Q m a=1 := by
    unfold Q accessCoordinate accessPosterior
    rw [slice_mass_total,slice_mass_total]
    exact conditional_total Prod.snd p m hm
  change 0≤(∑ m,w m*(1-Q m (guess i m))) ∧
      (∑ m,w m*(1-Q m (guess i m)))≤1
  constructor
  · apply Finset.sum_nonneg
    intro m _
    by_cases hm : w m=0
    · simp [hm]
    · exact mul_nonneg (hw0 m) (sub_nonneg.mpr
        (mass_le_one (Q m) (hQ0 m) (hQ1 m hm) _))
  · conv_rhs => rw [←hw1]
    apply Finset.sum_le_sum
    intro m _
    calc
      w m*(1-Q m (guess i m)) ≤ w m*1 :=
        mul_le_mul_of_nonneg_left (by linarith [hQ0 m (guess i m)]) (hw0 m)
      _ = _ := mul_one _

/-- The coordinate posterior is exactly the pushforward of the
original joint law's conditional source, including zero cells. -/
theorem access_coordinate_fano (p : (Fin r → A) × M → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) (guess : Fin r → M → A) (i : Fin r) :
    (∑ m,accessMessage p m*entropy (accessCoordinate p i m)) ≤
      fanoTerm (Fintype.card A) (accessError p guess i) := by
  classical
  let z : (Fin r → A) × M → A × M := fun x => (x.1 i,x.2)
  let P := sliceMass z p
  have hP0 : ∀ x,0≤P x := slice_nonneg z p hp
  have hP1 : ∑ x,P x=1 := (slice_mass_total z p).trans hp1
  have hW : sliceMass Prod.snd P = accessMessage p := by
    unfold P accessMessage
    rw [slice_composition]
    rfl
  have hQ (m : M) :
      sliceMass Prod.fst (conditionalMass Prod.snd P m) =
        accessCoordinate p i m := by
    unfold P accessCoordinate accessPosterior
    rw [←slice_conditional_composition z Prod.snd p m,
      slice_composition,slice_composition]
    rfl
  have h := fano_conditional P hP0 hP1 (guess i)
  rw [hW] at h
  simp_rw [hQ] at h
  exact h

/-- Classical random-access converse for an actual normalized joint
source/message law with exactly uniform input, without presupposing
the entropy-capacity or coordinate subadditivity premises. -/
theorem actual_access_sum (p : (Fin r → A) × M → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (hunif : sliceMass Prod.fst p=uniform (Fin r → A))
    (guess : Fin r → M → A) :
    (r:ℝ)*Real.log (Fintype.card A) -
      ∑ i,fanoTerm (Fintype.card A) (accessError p guess i) ≤
      Real.log (Fintype.card M) := by
  classical
  let w := accessMessage p
  let P := accessPosterior p
  have hw : ∀ m,0≤w m := slice_nonneg Prod.snd p hp
  have hcap := message_capacity p hp hp1
  change entropy (sliceMass Prod.fst p) -
    (∑ m,w m*entropy (P m)) ≤ _ at hcap
  rw [hunif,uniform_entropy,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at hcap
  have hsub :
      (∑ m,w m*entropy (P m)) ≤
        ∑ i : Fin r,∑ m,w m*entropy (accessCoordinate p i m) := by
    calc
      _ ≤ ∑ m,w m*∑ i : Fin r,entropy (accessCoordinate p i m) := by
        apply Finset.sum_le_sum
        intro m _
        by_cases hm : w m=0
        · simp [hm]
        · apply mul_le_mul_of_nonneg_left _ (hw m)
          have h0 : ∀ x,0≤P m x :=
            slice_nonneg _ _ (conditional_nonneg Prod.snd p hp m)
          have h1 : ∑ x,P m x=1 :=
            (slice_mass_total Prod.fst _).trans (conditional_total Prod.snd p m hm)
          exact entropy_subadditivity (I := Fin r) (X := fun _ => A) (P m) h0 h1
      _ = _ := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hf :
      (∑ i : Fin r,∑ m,w m*entropy (accessCoordinate p i m)) ≤
        ∑ i,fanoTerm (Fintype.card A) (accessError p guess i) :=
    Finset.sum_le_sum (fun i _ => access_coordinate_fano p hp hp1 guess i)
  linarith

/-- Independent side information: for each side-information value the
source law is uniform, but its encoding and decoder may be arbitrary.
This includes every finite shared/private seed tuple and all other
original registers. The side variable is not charged as message memory. -/
theorem actual_access_side {S : Type} [Fintype S]
    (weight : S → ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (p : S → (Fin r → A) × M → ℝ)
    (hp : ∀ s x,0≤p s x) (hp1 : ∀ s,∑ x,p s x=1)
    (hunif : ∀ s,sliceMass Prod.fst (p s)=uniform (Fin r → A))
    (guess : S → Fin r → M → A) :
    (r:ℝ)*Real.log (Fintype.card A) -
      ∑ i,fanoTerm (Fintype.card A)
        (∑ s,weight s*accessError (p s) (guess s) i) ≤
      Real.log (Fintype.card M) := by
  classical
  let q := Fintype.card A
  let C := Real.log (Fintype.card M)
  let L := (r:ℝ)*Real.log q
  let E := fun s i => accessError (p s) (guess s) i
  have hrow (s : S) : L ≤ C+∑ i,fanoTerm q (E s i) := by
    have h := actual_access_sum (p s) (hp s) (hp1 s) (hunif s) (guess s)
    linarith
  have hsum : L ≤ C + ∑ i,∑ s,weight s*fanoTerm q (E s i) := by
    calc
      L = ∑ s,weight s*L := by rw [←Finset.sum_mul,hw1,one_mul]
      _ ≤ ∑ s,weight s*(C+∑ i,fanoTerm q (E s i)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hrow s) (hw s)
      _ = _ := by
        simp_rw [mul_add,Finset.mul_sum]
        rw [Finset.sum_add_distrib,←Finset.sum_mul,hw1,one_mul,Finset.sum_comm]
  have hJ (i : Fin r) : (∑ s,weight s*fanoTerm q (E s i)) ≤
      fanoTerm q (∑ s,weight s*E s i) := by
    have hm : ∀ s ∈ (Finset.univ : Finset S),E s i ∈ Set.Icc (0:ℝ) 1 :=
      fun s _ => access_error_mem (p s) (hp s) (hp1 s) (guess s) i
    have h := (fano_concave q).le_map_sum (t := Finset.univ)
      (fun s _ => hw s) hw1 hm
    simpa only [smul_eq_mul] using h
  have hJsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) (fun i _ => hJ i)
  change L - ∑ i,fanoTerm q (∑ s,weight s*E s i) ≤ C
  linarith

/-- The manuscript's common per-coordinate-error converse, on the
literal family of joint laws with independent side information. -/
theorem actual_access_common_error {S : Type} [Fintype S]
    (weight : S → ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (p : S → (Fin r → A) × M → ℝ)
    (hp : ∀ s x,0≤p s x) (hp1 : ∀ s,∑ x,p s x=1)
    (hunif : ∀ s,sliceMass Prod.fst (p s)=uniform (Fin r → A))
    (guess : S → Fin r → M → A) (ε : ℝ)
    (hq : 2≤Fintype.card A) (hε : ε≤1-(Fintype.card A:ℝ)⁻¹)
    (herr : ∀ i,(∑ s,weight s*accessError (p s) (guess s) i)≤ε) :
    (r:ℝ)*(Real.log (Fintype.card A)-fanoTerm (Fintype.card A) ε) ≤
      Real.log (Fintype.card M) := by
  classical
  have hb := actual_access_side weight hw hw1 p hp hp1 hunif guess
  have hmono (i : Fin r) :
      fanoTerm (Fintype.card A) (∑ s,weight s*accessError (p s) (guess s) i) ≤
        fanoTerm (Fintype.card A) ε := by
    apply fano_monotone_before_uniform _ hq _ _ _ (herr i) hε
    exact Finset.sum_nonneg (fun s _ => mul_nonneg (hw s)
      (access_error_mem (p s) (hp s) (hp1 s) (guess s) i).1)
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) (fun i _ => hmono i)
  simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul] at hs
  nlinarith

end Nightfall.GSP.Fano
